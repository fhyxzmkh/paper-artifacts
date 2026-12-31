import V8Math.ScreenA106600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA106600Rows06144_06176 : List CellEndpoint := [
  ⟨3548448,3828380⟩,
  ⟨3548362,3828300⟩,
  ⟨3548276,3828220⟩,
  ⟨3548190,3828140⟩,
  ⟨3548104,3828060⟩,
  ⟨3548018,3827980⟩,
  ⟨3547932,3827900⟩,
  ⟨3547846,3827820⟩,
  ⟨3547761,3827740⟩,
  ⟨3547675,3827660⟩,
  ⟨3547589,3827580⟩,
  ⟨3547503,3827500⟩,
  ⟨3547417,3827420⟩,
  ⟨3547331,3827340⟩,
  ⟨3547245,3827260⟩,
  ⟨3547160,3827180⟩,
  ⟨3547074,3827100⟩,
  ⟨3546988,3827020⟩,
  ⟨3546902,3826940⟩,
  ⟨3546816,3826860⟩,
  ⟨3546731,3826780⟩,
  ⟨3546645,3826700⟩,
  ⟨3546559,3826620⟩,
  ⟨3546473,3826540⟩,
  ⟨3546388,3826460⟩,
  ⟨3546302,3826381⟩,
  ⟨3546216,3826301⟩,
  ⟨3546131,3826221⟩,
  ⟨3546045,3826141⟩,
  ⟨3545959,3826061⟩,
  ⟨3545874,3825982⟩,
  ⟨3545788,3825902⟩
]

theorem screenA106600Block06144_06176 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06144 screenA106600Boundary06176 screenA106600Rows06144_06176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 6144 screenA106600Rows06144_06176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows06176_06208 : List CellEndpoint := [
  ⟨3545703,3825822⟩,
  ⟨3545617,3825742⟩,
  ⟨3545531,3825662⟩,
  ⟨3545446,3825583⟩,
  ⟨3545360,3825503⟩,
  ⟨3545275,3825423⟩,
  ⟨3545189,3825344⟩,
  ⟨3545104,3825264⟩,
  ⟨3545018,3825184⟩,
  ⟨3544933,3825105⟩,
  ⟨3544847,3825025⟩,
  ⟨3544762,3824945⟩,
  ⟨3544676,3824866⟩,
  ⟨3544591,3824786⟩,
  ⟨3544505,3824706⟩,
  ⟨3544420,3824627⟩,
  ⟨3544334,3824547⟩,
  ⟨3544249,3824468⟩,
  ⟨3544164,3824388⟩,
  ⟨3544078,3824309⟩,
  ⟨3543993,3824229⟩,
  ⟨3543907,3824149⟩,
  ⟨3543822,3824070⟩,
  ⟨3543737,3823990⟩,
  ⟨3543651,3823911⟩,
  ⟨3543566,3823831⟩,
  ⟨3543481,3823752⟩,
  ⟨3543395,3823672⟩,
  ⟨3543310,3823593⟩,
  ⟨3543225,3823514⟩,
  ⟨3543140,3823434⟩,
  ⟨3543054,3823355⟩
]

theorem screenA106600Block06176_06208 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06176 screenA106600Boundary06208 screenA106600Rows06176_06208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 6176 screenA106600Rows06176_06208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows06208_06240 : List CellEndpoint := [
  ⟨3542969,3823275⟩,
  ⟨3542884,3823196⟩,
  ⟨3542799,3823117⟩,
  ⟨3542713,3823037⟩,
  ⟨3542628,3822958⟩,
  ⟨3542543,3822878⟩,
  ⟨3542458,3822799⟩,
  ⟨3542373,3822720⟩,
  ⟨3542288,3822640⟩,
  ⟨3542202,3822561⟩,
  ⟨3542117,3822482⟩,
  ⟨3542032,3822403⟩,
  ⟨3541947,3822323⟩,
  ⟨3541862,3822244⟩,
  ⟨3541777,3822165⟩,
  ⟨3541692,3822086⟩,
  ⟨3541607,3822006⟩,
  ⟨3541522,3821927⟩,
  ⟨3541437,3821848⟩,
  ⟨3541352,3821769⟩,
  ⟨3541267,3821690⟩,
  ⟨3541182,3821610⟩,
  ⟨3541097,3821531⟩,
  ⟨3541012,3821452⟩,
  ⟨3540927,3821373⟩,
  ⟨3540842,3821294⟩,
  ⟨3540757,3821215⟩,
  ⟨3540672,3821136⟩,
  ⟨3540587,3821057⟩,
  ⟨3540502,3820977⟩,
  ⟨3540417,3820898⟩,
  ⟨3540332,3820819⟩
]

theorem screenA106600Block06208_06240 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06208 screenA106600Boundary06240 screenA106600Rows06208_06240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 6208 screenA106600Rows06208_06240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows06240_06272 : List CellEndpoint := [
  ⟨3540247,3820740⟩,
  ⟨3540163,3820661⟩,
  ⟨3540078,3820582⟩,
  ⟨3539993,3820503⟩,
  ⟨3539908,3820424⟩,
  ⟨3539823,3820345⟩,
  ⟨3539738,3820266⟩,
  ⟨3539654,3820187⟩,
  ⟨3539569,3820108⟩,
  ⟨3539484,3820029⟩,
  ⟨3539399,3819950⟩,
  ⟨3539315,3819871⟩,
  ⟨3539230,3819793⟩,
  ⟨3539145,3819714⟩,
  ⟨3539060,3819635⟩,
  ⟨3538976,3819556⟩,
  ⟨3538891,3819477⟩,
  ⟨3538806,3819398⟩,
  ⟨3538722,3819319⟩,
  ⟨3538637,3819241⟩,
  ⟨3538552,3819162⟩,
  ⟨3538468,3819083⟩,
  ⟨3538383,3819004⟩,
  ⟨3538299,3818925⟩,
  ⟨3538214,3818846⟩,
  ⟨3538129,3818768⟩,
  ⟨3538045,3818689⟩,
  ⟨3537960,3818610⟩,
  ⟨3537876,3818531⟩,
  ⟨3537791,3818453⟩,
  ⟨3537707,3818374⟩,
  ⟨3537622,3818295⟩
]

theorem screenA106600Block06240_06272 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06240 screenA106600Boundary06272 screenA106600Rows06240_06272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 6240 screenA106600Rows06240_06272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows06272_06304 : List CellEndpoint := [
  ⟨3537538,3818217⟩,
  ⟨3537453,3818138⟩,
  ⟨3537369,3818059⟩,
  ⟨3537284,3817981⟩,
  ⟨3537200,3817902⟩,
  ⟨3537115,3817823⟩,
  ⟨3537031,3817745⟩,
  ⟨3536946,3817666⟩,
  ⟨3536862,3817588⟩,
  ⟨3536778,3817509⟩,
  ⟨3536693,3817430⟩,
  ⟨3536609,3817352⟩,
  ⟨3536525,3817273⟩,
  ⟨3536440,3817195⟩,
  ⟨3536356,3817116⟩,
  ⟨3536272,3817038⟩,
  ⟨3536187,3816959⟩,
  ⟨3536103,3816881⟩,
  ⟨3536019,3816802⟩,
  ⟨3535934,3816724⟩,
  ⟨3535850,3816645⟩,
  ⟨3535766,3816567⟩,
  ⟨3535682,3816488⟩,
  ⟨3535597,3816410⟩,
  ⟨3535513,3816331⟩,
  ⟨3535429,3816253⟩,
  ⟨3535345,3816175⟩,
  ⟨3535261,3816096⟩,
  ⟨3535176,3816018⟩,
  ⟨3535092,3815939⟩,
  ⟨3535008,3815861⟩,
  ⟨3534924,3815783⟩
]

theorem screenA106600Block06272_06304 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06272 screenA106600Boundary06304 screenA106600Rows06272_06304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 6272 screenA106600Rows06272_06304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows06304_06336 : List CellEndpoint := [
  ⟨3534840,3815704⟩,
  ⟨3534756,3815626⟩,
  ⟨3534671,3815548⟩,
  ⟨3534587,3815469⟩,
  ⟨3534503,3815391⟩,
  ⟨3534419,3815313⟩,
  ⟨3534335,3815235⟩,
  ⟨3534251,3815156⟩,
  ⟨3534167,3815078⟩,
  ⟨3534083,3815000⟩,
  ⟨3533999,3814922⟩,
  ⟨3533915,3814843⟩,
  ⟨3533831,3814765⟩,
  ⟨3533747,3814687⟩,
  ⟨3533663,3814609⟩,
  ⟨3533579,3814531⟩,
  ⟨3533495,3814453⟩,
  ⟨3533411,3814374⟩,
  ⟨3533327,3814296⟩,
  ⟨3533243,3814218⟩,
  ⟨3533159,3814140⟩,
  ⟨3533075,3814062⟩,
  ⟨3532991,3813984⟩,
  ⟨3532908,3813906⟩,
  ⟨3532824,3813828⟩,
  ⟨3532740,3813750⟩,
  ⟨3532656,3813672⟩,
  ⟨3532572,3813593⟩,
  ⟨3532488,3813515⟩,
  ⟨3532405,3813437⟩,
  ⟨3532321,3813359⟩,
  ⟨3532237,3813281⟩
]

theorem screenA106600Block06304_06336 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06304 screenA106600Boundary06336 screenA106600Rows06304_06336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 6304 screenA106600Rows06304_06336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows06336_06368 : List CellEndpoint := [
  ⟨3532153,3813203⟩,
  ⟨3532069,3813125⟩,
  ⟨3531986,3813047⟩,
  ⟨3531902,3812970⟩,
  ⟨3531818,3812892⟩,
  ⟨3531734,3812814⟩,
  ⟨3531651,3812736⟩,
  ⟨3531567,3812658⟩,
  ⟨3531483,3812580⟩,
  ⟨3531400,3812502⟩,
  ⟨3531316,3812424⟩,
  ⟨3531232,3812346⟩,
  ⟨3531149,3812268⟩,
  ⟨3531065,3812191⟩,
  ⟨3530981,3812113⟩,
  ⟨3530898,3812035⟩,
  ⟨3530814,3811957⟩,
  ⟨3530731,3811879⟩,
  ⟨3530647,3811802⟩,
  ⟨3530564,3811724⟩,
  ⟨3530480,3811646⟩,
  ⟨3530396,3811568⟩,
  ⟨3530313,3811490⟩,
  ⟨3530229,3811413⟩,
  ⟨3530146,3811335⟩,
  ⟨3530062,3811257⟩,
  ⟨3529979,3811180⟩,
  ⟨3529895,3811102⟩,
  ⟨3529812,3811024⟩,
  ⟨3529729,3810947⟩,
  ⟨3529645,3810869⟩,
  ⟨3529562,3810791⟩
]

theorem screenA106600Block06336_06368 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06336 screenA106600Boundary06368 screenA106600Rows06336_06368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 6336 screenA106600Rows06336_06368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows06368_06400 : List CellEndpoint := [
  ⟨3529478,3810714⟩,
  ⟨3529395,3810636⟩,
  ⟨3529311,3810558⟩,
  ⟨3529228,3810481⟩,
  ⟨3529145,3810403⟩,
  ⟨3529061,3810326⟩,
  ⟨3528978,3810248⟩,
  ⟨3528895,3810170⟩,
  ⟨3528811,3810093⟩,
  ⟨3528728,3810015⟩,
  ⟨3528645,3809938⟩,
  ⟨3528561,3809860⟩,
  ⟨3528478,3809783⟩,
  ⟨3528395,3809705⟩,
  ⟨3528312,3809628⟩,
  ⟨3528228,3809550⟩,
  ⟨3528145,3809473⟩,
  ⟨3528062,3809395⟩,
  ⟨3527979,3809318⟩,
  ⟨3527895,3809240⟩,
  ⟨3527812,3809163⟩,
  ⟨3527729,3809086⟩,
  ⟨3527646,3809008⟩,
  ⟨3527563,3808931⟩,
  ⟨3527480,3808853⟩,
  ⟨3527396,3808776⟩,
  ⟨3527313,3808699⟩,
  ⟨3527230,3808621⟩,
  ⟨3527147,3808544⟩,
  ⟨3527064,3808467⟩,
  ⟨3526981,3808389⟩,
  ⟨3526898,3808312⟩
]

theorem screenA106600Block06368_06400 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06368 screenA106600Boundary06400 screenA106600Rows06368_06400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 6368 screenA106600Rows06368_06400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows06400_06432 : List CellEndpoint := [
  ⟨3526815,3808235⟩,
  ⟨3526732,3808157⟩,
  ⟨3526649,3808080⟩,
  ⟨3526566,3808003⟩,
  ⟨3526483,3807926⟩,
  ⟨3526400,3807848⟩,
  ⟨3526317,3807771⟩,
  ⟨3526234,3807694⟩,
  ⟨3526151,3807617⟩,
  ⟨3526068,3807540⟩,
  ⟨3525985,3807462⟩,
  ⟨3525902,3807385⟩,
  ⟨3525819,3807308⟩,
  ⟨3525736,3807231⟩,
  ⟨3525653,3807154⟩,
  ⟨3525570,3807077⟩,
  ⟨3525487,3806999⟩,
  ⟨3525404,3806922⟩,
  ⟨3525321,3806845⟩,
  ⟨3525238,3806768⟩,
  ⟨3525156,3806691⟩,
  ⟨3525073,3806614⟩,
  ⟨3524990,3806537⟩,
  ⟨3524907,3806460⟩,
  ⟨3524824,3806383⟩,
  ⟨3524741,3806306⟩,
  ⟨3524659,3806229⟩,
  ⟨3524576,3806152⟩,
  ⟨3524493,3806075⟩,
  ⟨3524410,3805998⟩,
  ⟨3524328,3805921⟩,
  ⟨3524245,3805844⟩
]

theorem screenA106600Block06400_06432 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06400 screenA106600Boundary06432 screenA106600Rows06400_06432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 6400 screenA106600Rows06400_06432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows06432_06464 : List CellEndpoint := [
  ⟨3524162,3805767⟩,
  ⟨3524079,3805690⟩,
  ⟨3523997,3805613⟩,
  ⟨3523914,3805536⟩,
  ⟨3523831,3805459⟩,
  ⟨3523749,3805382⟩,
  ⟨3523666,3805305⟩,
  ⟨3523583,3805228⟩,
  ⟨3523501,3805152⟩,
  ⟨3523418,3805075⟩,
  ⟨3523336,3804998⟩,
  ⟨3523253,3804921⟩,
  ⟨3523170,3804844⟩,
  ⟨3523088,3804767⟩,
  ⟨3523005,3804691⟩,
  ⟨3522923,3804614⟩,
  ⟨3522840,3804537⟩,
  ⟨3522758,3804460⟩,
  ⟨3522675,3804383⟩,
  ⟨3522593,3804307⟩,
  ⟨3522510,3804230⟩,
  ⟨3522428,3804153⟩,
  ⟨3522345,3804077⟩,
  ⟨3522263,3804000⟩,
  ⟨3522180,3803923⟩,
  ⟨3522098,3803846⟩,
  ⟨3522015,3803770⟩,
  ⟨3521933,3803693⟩,
  ⟨3521851,3803616⟩,
  ⟨3521768,3803540⟩,
  ⟨3521686,3803463⟩,
  ⟨3521603,3803386⟩
]

theorem screenA106600Block06432_06464 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06432 screenA106600Boundary06464 screenA106600Rows06432_06464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 6432 screenA106600Rows06432_06464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows06464_06496 : List CellEndpoint := [
  ⟨3521521,3803310⟩,
  ⟨3521439,3803233⟩,
  ⟨3521356,3803157⟩,
  ⟨3521274,3803080⟩,
  ⟨3521192,3803003⟩,
  ⟨3521109,3802927⟩,
  ⟨3521027,3802850⟩,
  ⟨3520945,3802774⟩,
  ⟨3520862,3802697⟩,
  ⟨3520780,3802621⟩,
  ⟨3520698,3802544⟩,
  ⟨3520616,3802468⟩,
  ⟨3520533,3802391⟩,
  ⟨3520451,3802315⟩,
  ⟨3520369,3802238⟩,
  ⟨3520287,3802162⟩,
  ⟨3520205,3802085⟩,
  ⟨3520122,3802009⟩,
  ⟨3520040,3801932⟩,
  ⟨3519958,3801856⟩,
  ⟨3519876,3801780⟩,
  ⟨3519794,3801703⟩,
  ⟨3519712,3801627⟩,
  ⟨3519629,3801550⟩,
  ⟨3519547,3801474⟩,
  ⟨3519465,3801398⟩,
  ⟨3519383,3801321⟩,
  ⟨3519301,3801245⟩,
  ⟨3519219,3801169⟩,
  ⟨3519137,3801092⟩,
  ⟨3519055,3801016⟩,
  ⟨3518973,3800940⟩
]

theorem screenA106600Block06464_06496 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06464 screenA106600Boundary06496 screenA106600Rows06464_06496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 6464 screenA106600Rows06464_06496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows06496_06528 : List CellEndpoint := [
  ⟨3518891,3800863⟩,
  ⟨3518809,3800787⟩,
  ⟨3518727,3800711⟩,
  ⟨3518645,3800635⟩,
  ⟨3518563,3800558⟩,
  ⟨3518481,3800482⟩,
  ⟨3518399,3800406⟩,
  ⟨3518317,3800330⟩,
  ⟨3518235,3800254⟩,
  ⟨3518153,3800177⟩,
  ⟨3518071,3800101⟩,
  ⟨3517989,3800025⟩,
  ⟨3517907,3799949⟩,
  ⟨3517825,3799873⟩,
  ⟨3517744,3799797⟩,
  ⟨3517662,3799720⟩,
  ⟨3517580,3799644⟩,
  ⟨3517498,3799568⟩,
  ⟨3517416,3799492⟩,
  ⟨3517334,3799416⟩,
  ⟨3517252,3799340⟩,
  ⟨3517171,3799264⟩,
  ⟨3517089,3799188⟩,
  ⟨3517007,3799112⟩,
  ⟨3516925,3799036⟩,
  ⟨3516844,3798960⟩,
  ⟨3516762,3798884⟩,
  ⟨3516680,3798808⟩,
  ⟨3516598,3798732⟩,
  ⟨3516517,3798656⟩,
  ⟨3516435,3798580⟩,
  ⟨3516353,3798504⟩
]

theorem screenA106600Block06496_06528 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06496 screenA106600Boundary06528 screenA106600Rows06496_06528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 6496 screenA106600Rows06496_06528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows06528_06560 : List CellEndpoint := [
  ⟨3516271,3798428⟩,
  ⟨3516190,3798352⟩,
  ⟨3516108,3798276⟩,
  ⟨3516026,3798200⟩,
  ⟨3515945,3798124⟩,
  ⟨3515863,3798048⟩,
  ⟨3515782,3797972⟩,
  ⟨3515700,3797896⟩,
  ⟨3515618,3797821⟩,
  ⟨3515537,3797745⟩,
  ⟨3515455,3797669⟩,
  ⟨3515374,3797593⟩,
  ⟨3515292,3797517⟩,
  ⟨3515210,3797441⟩,
  ⟨3515129,3797365⟩,
  ⟨3515047,3797290⟩,
  ⟨3514966,3797214⟩,
  ⟨3514884,3797138⟩,
  ⟨3514803,3797062⟩,
  ⟨3514721,3796987⟩,
  ⟨3514640,3796911⟩,
  ⟨3514558,3796835⟩,
  ⟨3514477,3796759⟩,
  ⟨3514396,3796684⟩,
  ⟨3514314,3796608⟩,
  ⟨3514233,3796532⟩,
  ⟨3514151,3796457⟩,
  ⟨3514070,3796381⟩,
  ⟨3513988,3796305⟩,
  ⟨3513907,3796230⟩,
  ⟨3513826,3796154⟩,
  ⟨3513744,3796078⟩
]

theorem screenA106600Block06528_06560 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06528 screenA106600Boundary06560 screenA106600Rows06528_06560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 6528 screenA106600Rows06528_06560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows06560_06592 : List CellEndpoint := [
  ⟨3513663,3796003⟩,
  ⟨3513582,3795927⟩,
  ⟨3513500,3795851⟩,
  ⟨3513419,3795776⟩,
  ⟨3513338,3795700⟩,
  ⟨3513256,3795625⟩,
  ⟨3513175,3795549⟩,
  ⟨3513094,3795473⟩,
  ⟨3513013,3795398⟩,
  ⟨3512931,3795322⟩,
  ⟨3512850,3795247⟩,
  ⟨3512769,3795171⟩,
  ⟨3512688,3795096⟩,
  ⟨3512606,3795020⟩,
  ⟨3512525,3794945⟩,
  ⟨3512444,3794869⟩,
  ⟨3512363,3794794⟩,
  ⟨3512282,3794718⟩,
  ⟨3512200,3794643⟩,
  ⟨3512119,3794568⟩,
  ⟨3512038,3794492⟩,
  ⟨3511957,3794417⟩,
  ⟨3511876,3794341⟩,
  ⟨3511795,3794266⟩,
  ⟨3511714,3794191⟩,
  ⟨3511633,3794115⟩,
  ⟨3511552,3794040⟩,
  ⟨3511470,3793964⟩,
  ⟨3511389,3793889⟩,
  ⟨3511308,3793814⟩,
  ⟨3511227,3793738⟩,
  ⟨3511146,3793663⟩
]

theorem screenA106600Block06560_06592 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06560 screenA106600Boundary06592 screenA106600Rows06560_06592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 6560 screenA106600Rows06560_06592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows06592_06624 : List CellEndpoint := [
  ⟨3511065,3793588⟩,
  ⟨3510984,3793513⟩,
  ⟨3510903,3793437⟩,
  ⟨3510822,3793362⟩,
  ⟨3510741,3793287⟩,
  ⟨3510660,3793211⟩,
  ⟨3510579,3793136⟩,
  ⟨3510498,3793061⟩,
  ⟨3510418,3792986⟩,
  ⟨3510337,3792911⟩,
  ⟨3510256,3792835⟩,
  ⟨3510175,3792760⟩,
  ⟨3510094,3792685⟩,
  ⟨3510013,3792610⟩,
  ⟨3509932,3792535⟩,
  ⟨3509851,3792459⟩,
  ⟨3509770,3792384⟩,
  ⟨3509690,3792309⟩,
  ⟨3509609,3792234⟩,
  ⟨3509528,3792159⟩,
  ⟨3509447,3792084⟩,
  ⟨3509366,3792009⟩,
  ⟨3509285,3791934⟩,
  ⟨3509205,3791859⟩,
  ⟨3509124,3791784⟩,
  ⟨3509043,3791708⟩,
  ⟨3508962,3791633⟩,
  ⟨3508882,3791558⟩,
  ⟨3508801,3791483⟩,
  ⟨3508720,3791408⟩,
  ⟨3508639,3791333⟩,
  ⟨3508559,3791258⟩
]

theorem screenA106600Block06592_06624 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06592 screenA106600Boundary06624 screenA106600Rows06592_06624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 6592 screenA106600Rows06592_06624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows06624_06656 : List CellEndpoint := [
  ⟨3508478,3791183⟩,
  ⟨3508397,3791108⟩,
  ⟨3508317,3791033⟩,
  ⟨3508236,3790959⟩,
  ⟨3508155,3790884⟩,
  ⟨3508075,3790809⟩,
  ⟨3507994,3790734⟩,
  ⟨3507914,3790659⟩,
  ⟨3507833,3790584⟩,
  ⟨3507752,3790509⟩,
  ⟨3507672,3790434⟩,
  ⟨3507591,3790359⟩,
  ⟨3507511,3790284⟩,
  ⟨3507430,3790210⟩,
  ⟨3507349,3790135⟩,
  ⟨3507269,3790060⟩,
  ⟨3507188,3789985⟩,
  ⟨3507108,3789910⟩,
  ⟨3507027,3789835⟩,
  ⟨3506947,3789761⟩,
  ⟨3506866,3789686⟩,
  ⟨3506786,3789611⟩,
  ⟨3506705,3789536⟩,
  ⟨3506625,3789462⟩,
  ⟨3506545,3789387⟩,
  ⟨3506464,3789312⟩,
  ⟨3506384,3789237⟩,
  ⟨3506303,3789163⟩,
  ⟨3506223,3789088⟩,
  ⟨3506143,3789013⟩,
  ⟨3506062,3788939⟩,
  ⟨3505982,3788864⟩
]

theorem screenA106600Block06624_06656 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06624 screenA106600Boundary06656 screenA106600Rows06624_06656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 6624 screenA106600Rows06624_06656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows06144_06208 : List CellEndpoint := screenA106600Rows06144_06176++screenA106600Rows06176_06208
theorem screenA106600Block06144_06208 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06144 screenA106600Boundary06208 screenA106600Rows06144_06208 :=
  screenA106600Block06144_06176.append screenA106600Block06176_06208

def screenA106600Rows06208_06272 : List CellEndpoint := screenA106600Rows06208_06240++screenA106600Rows06240_06272
theorem screenA106600Block06208_06272 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06208 screenA106600Boundary06272 screenA106600Rows06208_06272 :=
  screenA106600Block06208_06240.append screenA106600Block06240_06272

def screenA106600Rows06144_06272 : List CellEndpoint := screenA106600Rows06144_06208++screenA106600Rows06208_06272
theorem screenA106600Block06144_06272 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06144 screenA106600Boundary06272 screenA106600Rows06144_06272 :=
  screenA106600Block06144_06208.append screenA106600Block06208_06272

def screenA106600Rows06272_06336 : List CellEndpoint := screenA106600Rows06272_06304++screenA106600Rows06304_06336
theorem screenA106600Block06272_06336 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06272 screenA106600Boundary06336 screenA106600Rows06272_06336 :=
  screenA106600Block06272_06304.append screenA106600Block06304_06336

def screenA106600Rows06336_06400 : List CellEndpoint := screenA106600Rows06336_06368++screenA106600Rows06368_06400
theorem screenA106600Block06336_06400 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06336 screenA106600Boundary06400 screenA106600Rows06336_06400 :=
  screenA106600Block06336_06368.append screenA106600Block06368_06400

def screenA106600Rows06272_06400 : List CellEndpoint := screenA106600Rows06272_06336++screenA106600Rows06336_06400
theorem screenA106600Block06272_06400 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06272 screenA106600Boundary06400 screenA106600Rows06272_06400 :=
  screenA106600Block06272_06336.append screenA106600Block06336_06400

def screenA106600Rows06144_06400 : List CellEndpoint := screenA106600Rows06144_06272++screenA106600Rows06272_06400
theorem screenA106600Block06144_06400 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06144 screenA106600Boundary06400 screenA106600Rows06144_06400 :=
  screenA106600Block06144_06272.append screenA106600Block06272_06400

def screenA106600Rows06400_06464 : List CellEndpoint := screenA106600Rows06400_06432++screenA106600Rows06432_06464
theorem screenA106600Block06400_06464 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06400 screenA106600Boundary06464 screenA106600Rows06400_06464 :=
  screenA106600Block06400_06432.append screenA106600Block06432_06464

def screenA106600Rows06464_06528 : List CellEndpoint := screenA106600Rows06464_06496++screenA106600Rows06496_06528
theorem screenA106600Block06464_06528 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06464 screenA106600Boundary06528 screenA106600Rows06464_06528 :=
  screenA106600Block06464_06496.append screenA106600Block06496_06528

def screenA106600Rows06400_06528 : List CellEndpoint := screenA106600Rows06400_06464++screenA106600Rows06464_06528
theorem screenA106600Block06400_06528 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06400 screenA106600Boundary06528 screenA106600Rows06400_06528 :=
  screenA106600Block06400_06464.append screenA106600Block06464_06528

def screenA106600Rows06528_06592 : List CellEndpoint := screenA106600Rows06528_06560++screenA106600Rows06560_06592
theorem screenA106600Block06528_06592 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06528 screenA106600Boundary06592 screenA106600Rows06528_06592 :=
  screenA106600Block06528_06560.append screenA106600Block06560_06592

def screenA106600Rows06592_06656 : List CellEndpoint := screenA106600Rows06592_06624++screenA106600Rows06624_06656
theorem screenA106600Block06592_06656 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06592 screenA106600Boundary06656 screenA106600Rows06592_06656 :=
  screenA106600Block06592_06624.append screenA106600Block06624_06656

def screenA106600Rows06528_06656 : List CellEndpoint := screenA106600Rows06528_06592++screenA106600Rows06592_06656
theorem screenA106600Block06528_06656 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06528 screenA106600Boundary06656 screenA106600Rows06528_06656 :=
  screenA106600Block06528_06592.append screenA106600Block06592_06656

def screenA106600Rows06400_06656 : List CellEndpoint := screenA106600Rows06400_06528++screenA106600Rows06528_06656
theorem screenA106600Block06400_06656 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06400 screenA106600Boundary06656 screenA106600Rows06400_06656 :=
  screenA106600Block06400_06528.append screenA106600Block06528_06656

def screenA106600Rows06144_06656 : List CellEndpoint := screenA106600Rows06144_06400++screenA106600Rows06400_06656
theorem screenA106600Block06144_06656 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06144 screenA106600Boundary06656 screenA106600Rows06144_06656 :=
  screenA106600Block06144_06400.append screenA106600Block06400_06656

end V8.RealModel.ScreenGrid
