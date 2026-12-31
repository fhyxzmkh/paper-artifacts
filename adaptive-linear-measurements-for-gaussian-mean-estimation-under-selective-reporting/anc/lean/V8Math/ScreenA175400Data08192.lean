import V8Math.ScreenA175400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA175400Rows08192_08224 : List CellEndpoint := [
  ⟨3535428,3816802⟩,
  ⟨3535363,3816741⟩,
  ⟨3535298,3816681⟩,
  ⟨3535233,3816621⟩,
  ⟨3535168,3816561⟩,
  ⟨3535103,3816500⟩,
  ⟨3535038,3816440⟩,
  ⟨3534973,3816380⟩,
  ⟨3534908,3816320⟩,
  ⟨3534843,3816260⟩,
  ⟨3534778,3816199⟩,
  ⟨3534713,3816139⟩,
  ⟨3534648,3816079⟩,
  ⟨3534583,3816019⟩,
  ⟨3534518,3815959⟩,
  ⟨3534453,3815898⟩,
  ⟨3534388,3815838⟩,
  ⟨3534323,3815778⟩,
  ⟨3534258,3815718⟩,
  ⟨3534193,3815658⟩,
  ⟨3534128,3815598⟩,
  ⟨3534063,3815538⟩,
  ⟨3533998,3815477⟩,
  ⟨3533933,3815417⟩,
  ⟨3533868,3815357⟩,
  ⟨3533804,3815297⟩,
  ⟨3533739,3815237⟩,
  ⟨3533674,3815177⟩,
  ⟨3533609,3815117⟩,
  ⟨3533544,3815057⟩,
  ⟨3533479,3814997⟩,
  ⟨3533414,3814937⟩
]

theorem screenA175400Block08192_08224 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08192 screenA175400Boundary08224 screenA175400Rows08192_08224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 8192 screenA175400Rows08192_08224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows08224_08256 : List CellEndpoint := [
  ⟨3533349,3814877⟩,
  ⟨3533285,3814816⟩,
  ⟨3533220,3814756⟩,
  ⟨3533155,3814696⟩,
  ⟨3533090,3814636⟩,
  ⟨3533025,3814576⟩,
  ⟨3532960,3814516⟩,
  ⟨3532896,3814456⟩,
  ⟨3532831,3814396⟩,
  ⟨3532766,3814336⟩,
  ⟨3532701,3814276⟩,
  ⟨3532636,3814216⟩,
  ⟨3532572,3814156⟩,
  ⟨3532507,3814096⟩,
  ⟨3532442,3814036⟩,
  ⟨3532377,3813976⟩,
  ⟨3532313,3813916⟩,
  ⟨3532248,3813857⟩,
  ⟨3532183,3813797⟩,
  ⟨3532118,3813737⟩,
  ⟨3532054,3813677⟩,
  ⟨3531989,3813617⟩,
  ⟨3531924,3813557⟩,
  ⟨3531859,3813497⟩,
  ⟨3531795,3813437⟩,
  ⟨3531730,3813377⟩,
  ⟨3531665,3813317⟩,
  ⟨3531601,3813257⟩,
  ⟨3531536,3813198⟩,
  ⟨3531471,3813138⟩,
  ⟨3531407,3813078⟩,
  ⟨3531342,3813018⟩
]

theorem screenA175400Block08224_08256 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08224 screenA175400Boundary08256 screenA175400Rows08224_08256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 8224 screenA175400Rows08224_08256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows08256_08288 : List CellEndpoint := [
  ⟨3531277,3812958⟩,
  ⟨3531213,3812898⟩,
  ⟨3531148,3812838⟩,
  ⟨3531083,3812779⟩,
  ⟨3531019,3812719⟩,
  ⟨3530954,3812659⟩,
  ⟨3530890,3812599⟩,
  ⟨3530825,3812539⟩,
  ⟨3530760,3812479⟩,
  ⟨3530696,3812420⟩,
  ⟨3530631,3812360⟩,
  ⟨3530567,3812300⟩,
  ⟨3530502,3812240⟩,
  ⟨3530437,3812181⟩,
  ⟨3530373,3812121⟩,
  ⟨3530308,3812061⟩,
  ⟨3530244,3812001⟩,
  ⟨3530179,3811942⟩,
  ⟨3530115,3811882⟩,
  ⟨3530050,3811822⟩,
  ⟨3529985,3811762⟩,
  ⟨3529921,3811703⟩,
  ⟨3529856,3811643⟩,
  ⟨3529792,3811583⟩,
  ⟨3529727,3811524⟩,
  ⟨3529663,3811464⟩,
  ⟨3529598,3811404⟩,
  ⟨3529534,3811344⟩,
  ⟨3529469,3811285⟩,
  ⟨3529405,3811225⟩,
  ⟨3529340,3811165⟩,
  ⟨3529276,3811106⟩
]

theorem screenA175400Block08256_08288 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08256 screenA175400Boundary08288 screenA175400Rows08256_08288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 8256 screenA175400Rows08256_08288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows08288_08320 : List CellEndpoint := [
  ⟨3529212,3811046⟩,
  ⟨3529147,3810987⟩,
  ⟨3529083,3810927⟩,
  ⟨3529018,3810867⟩,
  ⟨3528954,3810808⟩,
  ⟨3528889,3810748⟩,
  ⟨3528825,3810688⟩,
  ⟨3528761,3810629⟩,
  ⟨3528696,3810569⟩,
  ⟨3528632,3810510⟩,
  ⟨3528567,3810450⟩,
  ⟨3528503,3810390⟩,
  ⟨3528439,3810331⟩,
  ⟨3528374,3810271⟩,
  ⟨3528310,3810212⟩,
  ⟨3528245,3810152⟩,
  ⟨3528181,3810093⟩,
  ⟨3528117,3810033⟩,
  ⟨3528052,3809974⟩,
  ⟨3527988,3809914⟩,
  ⟨3527924,3809855⟩,
  ⟨3527859,3809795⟩,
  ⟨3527795,3809735⟩,
  ⟨3527731,3809676⟩,
  ⟨3527667,3809617⟩,
  ⟨3527602,3809557⟩,
  ⟨3527538,3809498⟩,
  ⟨3527474,3809438⟩,
  ⟨3527409,3809379⟩,
  ⟨3527345,3809319⟩,
  ⟨3527281,3809260⟩,
  ⟨3527217,3809200⟩
]

theorem screenA175400Block08288_08320 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08288 screenA175400Boundary08320 screenA175400Rows08288_08320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 8288 screenA175400Rows08288_08320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows08320_08352 : List CellEndpoint := [
  ⟨3527152,3809141⟩,
  ⟨3527088,3809081⟩,
  ⟨3527024,3809022⟩,
  ⟨3526960,3808962⟩,
  ⟨3526896,3808903⟩,
  ⟨3526831,3808844⟩,
  ⟨3526767,3808784⟩,
  ⟨3526703,3808725⟩,
  ⟨3526639,3808665⟩,
  ⟨3526575,3808606⟩,
  ⟨3526510,3808547⟩,
  ⟨3526446,3808487⟩,
  ⟨3526382,3808428⟩,
  ⟨3526318,3808369⟩,
  ⟨3526254,3808309⟩,
  ⟨3526190,3808250⟩,
  ⟨3526125,3808190⟩,
  ⟨3526061,3808131⟩,
  ⟨3525997,3808072⟩,
  ⟨3525933,3808012⟩,
  ⟨3525869,3807953⟩,
  ⟨3525805,3807894⟩,
  ⟨3525741,3807835⟩,
  ⟨3525677,3807775⟩,
  ⟨3525613,3807716⟩,
  ⟨3525548,3807657⟩,
  ⟨3525484,3807597⟩,
  ⟨3525420,3807538⟩,
  ⟨3525356,3807479⟩,
  ⟨3525292,3807420⟩,
  ⟨3525228,3807360⟩,
  ⟨3525164,3807301⟩
]

theorem screenA175400Block08320_08352 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08320 screenA175400Boundary08352 screenA175400Rows08320_08352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 8320 screenA175400Rows08320_08352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows08352_08384 : List CellEndpoint := [
  ⟨3525100,3807242⟩,
  ⟨3525036,3807183⟩,
  ⟨3524972,3807123⟩,
  ⟨3524908,3807064⟩,
  ⟨3524844,3807005⟩,
  ⟨3524780,3806946⟩,
  ⟨3524716,3806886⟩,
  ⟨3524652,3806827⟩,
  ⟨3524588,3806768⟩,
  ⟨3524524,3806709⟩,
  ⟨3524460,3806650⟩,
  ⟨3524396,3806591⟩,
  ⟨3524332,3806531⟩,
  ⟨3524268,3806472⟩,
  ⟨3524204,3806413⟩,
  ⟨3524140,3806354⟩,
  ⟨3524076,3806295⟩,
  ⟨3524012,3806236⟩,
  ⟨3523948,3806177⟩,
  ⟨3523884,3806117⟩,
  ⟨3523821,3806058⟩,
  ⟨3523757,3805999⟩,
  ⟨3523693,3805940⟩,
  ⟨3523629,3805881⟩,
  ⟨3523565,3805822⟩,
  ⟨3523501,3805763⟩,
  ⟨3523437,3805704⟩,
  ⟨3523373,3805645⟩,
  ⟨3523309,3805586⟩,
  ⟨3523246,3805526⟩,
  ⟨3523182,3805467⟩,
  ⟨3523118,3805408⟩
]

theorem screenA175400Block08352_08384 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08352 screenA175400Boundary08384 screenA175400Rows08352_08384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 8352 screenA175400Rows08352_08384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows08384_08416 : List CellEndpoint := [
  ⟨3523054,3805349⟩,
  ⟨3522990,3805290⟩,
  ⟨3522926,3805231⟩,
  ⟨3522863,3805172⟩,
  ⟨3522799,3805113⟩,
  ⟨3522735,3805054⟩,
  ⟨3522671,3804995⟩,
  ⟨3522607,3804936⟩,
  ⟨3522544,3804877⟩,
  ⟨3522480,3804818⟩,
  ⟨3522416,3804759⟩,
  ⟨3522352,3804700⟩,
  ⟨3522288,3804641⟩,
  ⟨3522225,3804582⟩,
  ⟨3522161,3804523⟩,
  ⟨3522097,3804464⟩,
  ⟨3522033,3804405⟩,
  ⟨3521970,3804347⟩,
  ⟨3521906,3804288⟩,
  ⟨3521842,3804229⟩,
  ⟨3521778,3804170⟩,
  ⟨3521715,3804111⟩,
  ⟨3521651,3804052⟩,
  ⟨3521587,3803993⟩,
  ⟨3521524,3803934⟩,
  ⟨3521460,3803875⟩,
  ⟨3521396,3803816⟩,
  ⟨3521333,3803757⟩,
  ⟨3521269,3803699⟩,
  ⟨3521205,3803640⟩,
  ⟨3521142,3803581⟩,
  ⟨3521078,3803522⟩
]

theorem screenA175400Block08384_08416 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08384 screenA175400Boundary08416 screenA175400Rows08384_08416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 8384 screenA175400Rows08384_08416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows08416_08448 : List CellEndpoint := [
  ⟨3521014,3803463⟩,
  ⟨3520951,3803404⟩,
  ⟨3520887,3803345⟩,
  ⟨3520824,3803287⟩,
  ⟨3520760,3803228⟩,
  ⟨3520696,3803169⟩,
  ⟨3520633,3803110⟩,
  ⟨3520569,3803051⟩,
  ⟨3520505,3802993⟩,
  ⟨3520442,3802934⟩,
  ⟨3520378,3802875⟩,
  ⟨3520315,3802816⟩,
  ⟨3520251,3802758⟩,
  ⟨3520188,3802699⟩,
  ⟨3520124,3802640⟩,
  ⟨3520061,3802581⟩,
  ⟨3519997,3802522⟩,
  ⟨3519933,3802464⟩,
  ⟨3519870,3802405⟩,
  ⟨3519806,3802346⟩,
  ⟨3519743,3802288⟩,
  ⟨3519679,3802229⟩,
  ⟨3519616,3802170⟩,
  ⟨3519552,3802111⟩,
  ⟨3519489,3802053⟩,
  ⟨3519425,3801994⟩,
  ⟨3519362,3801935⟩,
  ⟨3519298,3801877⟩,
  ⟨3519235,3801818⟩,
  ⟨3519172,3801759⟩,
  ⟨3519108,3801701⟩,
  ⟨3519045,3801642⟩
]

theorem screenA175400Block08416_08448 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08416 screenA175400Boundary08448 screenA175400Rows08416_08448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 8416 screenA175400Rows08416_08448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows08448_08480 : List CellEndpoint := [
  ⟨3518981,3801583⟩,
  ⟨3518918,3801525⟩,
  ⟨3518854,3801466⟩,
  ⟨3518791,3801407⟩,
  ⟨3518727,3801349⟩,
  ⟨3518664,3801290⟩,
  ⟨3518601,3801232⟩,
  ⟨3518537,3801173⟩,
  ⟨3518474,3801114⟩,
  ⟨3518410,3801056⟩,
  ⟨3518347,3800997⟩,
  ⟨3518284,3800939⟩,
  ⟨3518220,3800880⟩,
  ⟨3518157,3800821⟩,
  ⟨3518094,3800763⟩,
  ⟨3518030,3800704⟩,
  ⟨3517967,3800646⟩,
  ⟨3517904,3800587⟩,
  ⟨3517840,3800529⟩,
  ⟨3517777,3800470⟩,
  ⟨3517714,3800412⟩,
  ⟨3517650,3800353⟩,
  ⟨3517587,3800295⟩,
  ⟨3517524,3800236⟩,
  ⟨3517460,3800178⟩,
  ⟨3517397,3800119⟩,
  ⟨3517334,3800061⟩,
  ⟨3517271,3800002⟩,
  ⟨3517207,3799944⟩,
  ⟨3517144,3799885⟩,
  ⟨3517081,3799827⟩,
  ⟨3517018,3799768⟩
]

theorem screenA175400Block08448_08480 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08448 screenA175400Boundary08480 screenA175400Rows08448_08480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 8448 screenA175400Rows08448_08480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows08480_08512 : List CellEndpoint := [
  ⟨3516954,3799710⟩,
  ⟨3516891,3799651⟩,
  ⟨3516828,3799593⟩,
  ⟨3516765,3799534⟩,
  ⟨3516701,3799476⟩,
  ⟨3516638,3799418⟩,
  ⟨3516575,3799359⟩,
  ⟨3516512,3799301⟩,
  ⟨3516449,3799242⟩,
  ⟨3516385,3799184⟩,
  ⟨3516322,3799126⟩,
  ⟨3516259,3799067⟩,
  ⟨3516196,3799009⟩,
  ⟨3516133,3798950⟩,
  ⟨3516070,3798892⟩,
  ⟨3516006,3798834⟩,
  ⟨3515943,3798775⟩,
  ⟨3515880,3798717⟩,
  ⟨3515817,3798659⟩,
  ⟨3515754,3798600⟩,
  ⟨3515691,3798542⟩,
  ⟨3515628,3798484⟩,
  ⟨3515565,3798425⟩,
  ⟨3515501,3798367⟩,
  ⟨3515438,3798309⟩,
  ⟨3515375,3798250⟩,
  ⟨3515312,3798192⟩,
  ⟨3515249,3798134⟩,
  ⟨3515186,3798076⟩,
  ⟨3515123,3798017⟩,
  ⟨3515060,3797959⟩,
  ⟨3514997,3797901⟩
]

theorem screenA175400Block08480_08512 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08480 screenA175400Boundary08512 screenA175400Rows08480_08512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 8480 screenA175400Rows08480_08512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows08512_08544 : List CellEndpoint := [
  ⟨3514934,3797843⟩,
  ⟨3514871,3797784⟩,
  ⟨3514808,3797726⟩,
  ⟨3514745,3797668⟩,
  ⟨3514682,3797610⟩,
  ⟨3514619,3797551⟩,
  ⟨3514556,3797493⟩,
  ⟨3514493,3797435⟩,
  ⟨3514430,3797377⟩,
  ⟨3514367,3797318⟩,
  ⟨3514304,3797260⟩,
  ⟨3514241,3797202⟩,
  ⟨3514178,3797144⟩,
  ⟨3514115,3797086⟩,
  ⟨3514052,3797028⟩,
  ⟨3513989,3796969⟩,
  ⟨3513926,3796911⟩,
  ⟨3513863,3796853⟩,
  ⟨3513800,3796795⟩,
  ⟨3513737,3796737⟩,
  ⟨3513674,3796679⟩,
  ⟨3513611,3796620⟩,
  ⟨3513548,3796562⟩,
  ⟨3513485,3796504⟩,
  ⟨3513422,3796446⟩,
  ⟨3513360,3796388⟩,
  ⟨3513297,3796330⟩,
  ⟨3513234,3796272⟩,
  ⟨3513171,3796214⟩,
  ⟨3513108,3796156⟩,
  ⟨3513045,3796098⟩,
  ⟨3512982,3796039⟩
]

theorem screenA175400Block08512_08544 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08512 screenA175400Boundary08544 screenA175400Rows08512_08544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 8512 screenA175400Rows08512_08544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows08544_08576 : List CellEndpoint := [
  ⟨3512919,3795981⟩,
  ⟨3512857,3795923⟩,
  ⟨3512794,3795865⟩,
  ⟨3512731,3795807⟩,
  ⟨3512668,3795749⟩,
  ⟨3512605,3795691⟩,
  ⟨3512542,3795633⟩,
  ⟨3512480,3795575⟩,
  ⟨3512417,3795517⟩,
  ⟨3512354,3795459⟩,
  ⟨3512291,3795401⟩,
  ⟨3512228,3795343⟩,
  ⟨3512166,3795285⟩,
  ⟨3512103,3795227⟩,
  ⟨3512040,3795169⟩,
  ⟨3511977,3795111⟩,
  ⟨3511915,3795053⟩,
  ⟨3511852,3794995⟩,
  ⟨3511789,3794937⟩,
  ⟨3511726,3794879⟩,
  ⟨3511664,3794821⟩,
  ⟨3511601,3794763⟩,
  ⟨3511538,3794705⟩,
  ⟨3511476,3794648⟩,
  ⟨3511413,3794590⟩,
  ⟨3511350,3794532⟩,
  ⟨3511287,3794474⟩,
  ⟨3511225,3794416⟩,
  ⟨3511162,3794358⟩,
  ⟨3511099,3794300⟩,
  ⟨3511037,3794242⟩,
  ⟨3510974,3794184⟩
]

theorem screenA175400Block08544_08576 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08544 screenA175400Boundary08576 screenA175400Rows08544_08576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 8544 screenA175400Rows08544_08576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows08576_08608 : List CellEndpoint := [
  ⟨3510911,3794126⟩,
  ⟨3510849,3794069⟩,
  ⟨3510786,3794011⟩,
  ⟨3510723,3793953⟩,
  ⟨3510661,3793895⟩,
  ⟨3510598,3793837⟩,
  ⟨3510535,3793779⟩,
  ⟨3510473,3793721⟩,
  ⟨3510410,3793664⟩,
  ⟨3510348,3793606⟩,
  ⟨3510285,3793548⟩,
  ⟨3510222,3793490⟩,
  ⟨3510160,3793432⟩,
  ⟨3510097,3793375⟩,
  ⟨3510035,3793317⟩,
  ⟨3509972,3793259⟩,
  ⟨3509910,3793201⟩,
  ⟨3509847,3793143⟩,
  ⟨3509784,3793086⟩,
  ⟨3509722,3793028⟩,
  ⟨3509659,3792970⟩,
  ⟨3509597,3792912⟩,
  ⟨3509534,3792855⟩,
  ⟨3509472,3792797⟩,
  ⟨3509409,3792739⟩,
  ⟨3509347,3792682⟩,
  ⟨3509284,3792624⟩,
  ⟨3509222,3792566⟩,
  ⟨3509159,3792508⟩,
  ⟨3509097,3792451⟩,
  ⟨3509034,3792393⟩,
  ⟨3508972,3792335⟩
]

theorem screenA175400Block08576_08608 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08576 screenA175400Boundary08608 screenA175400Rows08576_08608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 8576 screenA175400Rows08576_08608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows08608_08640 : List CellEndpoint := [
  ⟨3508909,3792278⟩,
  ⟨3508847,3792220⟩,
  ⟨3508784,3792162⟩,
  ⟨3508722,3792105⟩,
  ⟨3508660,3792047⟩,
  ⟨3508597,3791989⟩,
  ⟨3508535,3791932⟩,
  ⟨3508472,3791874⟩,
  ⟨3508410,3791816⟩,
  ⟨3508347,3791759⟩,
  ⟨3508285,3791701⟩,
  ⟨3508223,3791643⟩,
  ⟨3508160,3791586⟩,
  ⟨3508098,3791528⟩,
  ⟨3508035,3791471⟩,
  ⟨3507973,3791413⟩,
  ⟨3507911,3791355⟩,
  ⟨3507848,3791298⟩,
  ⟨3507786,3791240⟩,
  ⟨3507724,3791183⟩,
  ⟨3507661,3791125⟩,
  ⟨3507599,3791068⟩,
  ⟨3507537,3791010⟩,
  ⟨3507474,3790952⟩,
  ⟨3507412,3790895⟩,
  ⟨3507350,3790837⟩,
  ⟨3507287,3790780⟩,
  ⟨3507225,3790722⟩,
  ⟨3507163,3790665⟩,
  ⟨3507100,3790607⟩,
  ⟨3507038,3790550⟩,
  ⟨3506976,3790492⟩
]

theorem screenA175400Block08608_08640 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08608 screenA175400Boundary08640 screenA175400Rows08608_08640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 8608 screenA175400Rows08608_08640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows08640_08672 : List CellEndpoint := [
  ⟨3506913,3790435⟩,
  ⟨3506851,3790377⟩,
  ⟨3506789,3790320⟩,
  ⟨3506727,3790262⟩,
  ⟨3506664,3790205⟩,
  ⟨3506602,3790147⟩,
  ⟨3506540,3790090⟩,
  ⟨3506478,3790032⟩,
  ⟨3506415,3789975⟩,
  ⟨3506353,3789918⟩,
  ⟨3506291,3789860⟩,
  ⟨3506229,3789803⟩,
  ⟨3506167,3789745⟩,
  ⟨3506104,3789688⟩,
  ⟨3506042,3789630⟩,
  ⟨3505980,3789573⟩,
  ⟨3505918,3789516⟩,
  ⟨3505856,3789458⟩,
  ⟨3505793,3789401⟩,
  ⟨3505731,3789343⟩,
  ⟨3505669,3789286⟩,
  ⟨3505607,3789229⟩,
  ⟨3505545,3789171⟩,
  ⟨3505483,3789114⟩,
  ⟨3505421,3789057⟩,
  ⟨3505358,3788999⟩,
  ⟨3505296,3788942⟩,
  ⟨3505234,3788885⟩,
  ⟨3505172,3788827⟩,
  ⟨3505110,3788770⟩,
  ⟨3505048,3788713⟩,
  ⟨3504986,3788655⟩
]

theorem screenA175400Block08640_08672 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08640 screenA175400Boundary08672 screenA175400Rows08640_08672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 8640 screenA175400Rows08640_08672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows08672_08704 : List CellEndpoint := [
  ⟨3504924,3788598⟩,
  ⟨3504862,3788541⟩,
  ⟨3504799,3788483⟩,
  ⟨3504737,3788426⟩,
  ⟨3504675,3788369⟩,
  ⟨3504613,3788312⟩,
  ⟨3504551,3788254⟩,
  ⟨3504489,3788197⟩,
  ⟨3504427,3788140⟩,
  ⟨3504365,3788082⟩,
  ⟨3504303,3788025⟩,
  ⟨3504241,3787968⟩,
  ⟨3504179,3787911⟩,
  ⟨3504117,3787854⟩,
  ⟨3504055,3787796⟩,
  ⟨3503993,3787739⟩,
  ⟨3503931,3787682⟩,
  ⟨3503869,3787625⟩,
  ⟨3503807,3787567⟩,
  ⟨3503745,3787510⟩,
  ⟨3503683,3787453⟩,
  ⟨3503621,3787396⟩,
  ⟨3503559,3787339⟩,
  ⟨3503497,3787281⟩,
  ⟨3503435,3787224⟩,
  ⟨3503373,3787167⟩,
  ⟨3503311,3787110⟩,
  ⟨3503249,3787053⟩,
  ⟨3503187,3786996⟩,
  ⟨3503126,3786939⟩,
  ⟨3503064,3786881⟩,
  ⟨3503002,3786824⟩
]

theorem screenA175400Block08672_08704 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08672 screenA175400Boundary08704 screenA175400Rows08672_08704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 8672 screenA175400Rows08672_08704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows08192_08256 : List CellEndpoint := screenA175400Rows08192_08224++screenA175400Rows08224_08256
theorem screenA175400Block08192_08256 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08192 screenA175400Boundary08256 screenA175400Rows08192_08256 :=
  screenA175400Block08192_08224.append screenA175400Block08224_08256

def screenA175400Rows08256_08320 : List CellEndpoint := screenA175400Rows08256_08288++screenA175400Rows08288_08320
theorem screenA175400Block08256_08320 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08256 screenA175400Boundary08320 screenA175400Rows08256_08320 :=
  screenA175400Block08256_08288.append screenA175400Block08288_08320

def screenA175400Rows08192_08320 : List CellEndpoint := screenA175400Rows08192_08256++screenA175400Rows08256_08320
theorem screenA175400Block08192_08320 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08192 screenA175400Boundary08320 screenA175400Rows08192_08320 :=
  screenA175400Block08192_08256.append screenA175400Block08256_08320

def screenA175400Rows08320_08384 : List CellEndpoint := screenA175400Rows08320_08352++screenA175400Rows08352_08384
theorem screenA175400Block08320_08384 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08320 screenA175400Boundary08384 screenA175400Rows08320_08384 :=
  screenA175400Block08320_08352.append screenA175400Block08352_08384

def screenA175400Rows08384_08448 : List CellEndpoint := screenA175400Rows08384_08416++screenA175400Rows08416_08448
theorem screenA175400Block08384_08448 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08384 screenA175400Boundary08448 screenA175400Rows08384_08448 :=
  screenA175400Block08384_08416.append screenA175400Block08416_08448

def screenA175400Rows08320_08448 : List CellEndpoint := screenA175400Rows08320_08384++screenA175400Rows08384_08448
theorem screenA175400Block08320_08448 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08320 screenA175400Boundary08448 screenA175400Rows08320_08448 :=
  screenA175400Block08320_08384.append screenA175400Block08384_08448

def screenA175400Rows08192_08448 : List CellEndpoint := screenA175400Rows08192_08320++screenA175400Rows08320_08448
theorem screenA175400Block08192_08448 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08192 screenA175400Boundary08448 screenA175400Rows08192_08448 :=
  screenA175400Block08192_08320.append screenA175400Block08320_08448

def screenA175400Rows08448_08512 : List CellEndpoint := screenA175400Rows08448_08480++screenA175400Rows08480_08512
theorem screenA175400Block08448_08512 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08448 screenA175400Boundary08512 screenA175400Rows08448_08512 :=
  screenA175400Block08448_08480.append screenA175400Block08480_08512

def screenA175400Rows08512_08576 : List CellEndpoint := screenA175400Rows08512_08544++screenA175400Rows08544_08576
theorem screenA175400Block08512_08576 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08512 screenA175400Boundary08576 screenA175400Rows08512_08576 :=
  screenA175400Block08512_08544.append screenA175400Block08544_08576

def screenA175400Rows08448_08576 : List CellEndpoint := screenA175400Rows08448_08512++screenA175400Rows08512_08576
theorem screenA175400Block08448_08576 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08448 screenA175400Boundary08576 screenA175400Rows08448_08576 :=
  screenA175400Block08448_08512.append screenA175400Block08512_08576

def screenA175400Rows08576_08640 : List CellEndpoint := screenA175400Rows08576_08608++screenA175400Rows08608_08640
theorem screenA175400Block08576_08640 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08576 screenA175400Boundary08640 screenA175400Rows08576_08640 :=
  screenA175400Block08576_08608.append screenA175400Block08608_08640

def screenA175400Rows08640_08704 : List CellEndpoint := screenA175400Rows08640_08672++screenA175400Rows08672_08704
theorem screenA175400Block08640_08704 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08640 screenA175400Boundary08704 screenA175400Rows08640_08704 :=
  screenA175400Block08640_08672.append screenA175400Block08672_08704

def screenA175400Rows08576_08704 : List CellEndpoint := screenA175400Rows08576_08640++screenA175400Rows08640_08704
theorem screenA175400Block08576_08704 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08576 screenA175400Boundary08704 screenA175400Rows08576_08704 :=
  screenA175400Block08576_08640.append screenA175400Block08640_08704

def screenA175400Rows08448_08704 : List CellEndpoint := screenA175400Rows08448_08576++screenA175400Rows08576_08704
theorem screenA175400Block08448_08704 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08448 screenA175400Boundary08704 screenA175400Rows08448_08704 :=
  screenA175400Block08448_08576.append screenA175400Block08576_08704

def screenA175400Rows08192_08704 : List CellEndpoint := screenA175400Rows08192_08448++screenA175400Rows08448_08704
theorem screenA175400Block08192_08704 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08192 screenA175400Boundary08704 screenA175400Rows08192_08704 :=
  screenA175400Block08192_08448.append screenA175400Block08448_08704

end V8.RealModel.ScreenGrid
