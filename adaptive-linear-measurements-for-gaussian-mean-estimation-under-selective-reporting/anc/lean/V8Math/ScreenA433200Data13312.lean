import V8Math.ScreenA433200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA433200Rows13312_13344 : List CellEndpoint := [
  ⟨3527422,3814105⟩,
  ⟨3527381,3814068⟩,
  ⟨3527339,3814031⟩,
  ⟨3527298,3813993⟩,
  ⟨3527256,3813956⟩,
  ⟨3527215,3813919⟩,
  ⟨3527174,3813882⟩,
  ⟨3527132,3813845⟩,
  ⟨3527091,3813808⟩,
  ⟨3527050,3813771⟩,
  ⟨3527008,3813734⟩,
  ⟨3526967,3813697⟩,
  ⟨3526926,3813660⟩,
  ⟨3526884,3813623⟩,
  ⟨3526843,3813585⟩,
  ⟨3526802,3813548⟩,
  ⟨3526760,3813511⟩,
  ⟨3526719,3813474⟩,
  ⟨3526678,3813437⟩,
  ⟨3526636,3813400⟩,
  ⟨3526595,3813363⟩,
  ⟨3526554,3813326⟩,
  ⟨3526512,3813289⟩,
  ⟨3526471,3813252⟩,
  ⟨3526430,3813215⟩,
  ⟨3526388,3813178⟩,
  ⟨3526347,3813141⟩,
  ⟨3526306,3813104⟩,
  ⟨3526264,3813067⟩,
  ⟨3526223,3813030⟩,
  ⟨3526182,3812993⟩,
  ⟨3526140,3812956⟩
]

theorem screenA433200Block13312_13344 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13312 screenA433200Boundary13344 screenA433200Rows13312_13344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 13312 screenA433200Rows13312_13344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows13344_13376 : List CellEndpoint := [
  ⟨3526099,3812919⟩,
  ⟨3526058,3812882⟩,
  ⟨3526017,3812845⟩,
  ⟨3525975,3812807⟩,
  ⟨3525934,3812770⟩,
  ⟨3525893,3812733⟩,
  ⟨3525851,3812696⟩,
  ⟨3525810,3812659⟩,
  ⟨3525769,3812622⟩,
  ⟨3525728,3812585⟩,
  ⟨3525686,3812548⟩,
  ⟨3525645,3812511⟩,
  ⟨3525604,3812474⟩,
  ⟨3525563,3812437⟩,
  ⟨3525521,3812400⟩,
  ⟨3525480,3812363⟩,
  ⟨3525439,3812326⟩,
  ⟨3525397,3812289⟩,
  ⟨3525356,3812252⟩,
  ⟨3525315,3812215⟩,
  ⟨3525274,3812178⟩,
  ⟨3525232,3812141⟩,
  ⟨3525191,3812105⟩,
  ⟨3525150,3812068⟩,
  ⟨3525109,3812031⟩,
  ⟨3525068,3811994⟩,
  ⟨3525026,3811957⟩,
  ⟨3524985,3811920⟩,
  ⟨3524944,3811883⟩,
  ⟨3524903,3811846⟩,
  ⟨3524861,3811809⟩,
  ⟨3524820,3811772⟩
]

theorem screenA433200Block13344_13376 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13344 screenA433200Boundary13376 screenA433200Rows13344_13376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 13344 screenA433200Rows13344_13376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows13376_13408 : List CellEndpoint := [
  ⟨3524779,3811735⟩,
  ⟨3524738,3811698⟩,
  ⟨3524696,3811661⟩,
  ⟨3524655,3811624⟩,
  ⟨3524614,3811587⟩,
  ⟨3524573,3811550⟩,
  ⟨3524532,3811513⟩,
  ⟨3524490,3811476⟩,
  ⟨3524449,3811439⟩,
  ⟨3524408,3811402⟩,
  ⟨3524367,3811365⟩,
  ⟨3524326,3811329⟩,
  ⟨3524284,3811292⟩,
  ⟨3524243,3811255⟩,
  ⟨3524202,3811218⟩,
  ⟨3524161,3811181⟩,
  ⟨3524120,3811144⟩,
  ⟨3524079,3811107⟩,
  ⟨3524037,3811070⟩,
  ⟨3523996,3811033⟩,
  ⟨3523955,3810996⟩,
  ⟨3523914,3810959⟩,
  ⟨3523873,3810923⟩,
  ⟨3523832,3810886⟩,
  ⟨3523790,3810849⟩,
  ⟨3523749,3810812⟩,
  ⟨3523708,3810775⟩,
  ⟨3523667,3810738⟩,
  ⟨3523626,3810701⟩,
  ⟨3523585,3810664⟩,
  ⟨3523543,3810627⟩,
  ⟨3523502,3810591⟩
]

theorem screenA433200Block13376_13408 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13376 screenA433200Boundary13408 screenA433200Rows13376_13408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 13376 screenA433200Rows13376_13408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows13408_13440 : List CellEndpoint := [
  ⟨3523461,3810554⟩,
  ⟨3523420,3810517⟩,
  ⟨3523379,3810480⟩,
  ⟨3523338,3810443⟩,
  ⟨3523297,3810406⟩,
  ⟨3523256,3810369⟩,
  ⟨3523214,3810332⟩,
  ⟨3523173,3810296⟩,
  ⟨3523132,3810259⟩,
  ⟨3523091,3810222⟩,
  ⟨3523050,3810185⟩,
  ⟨3523009,3810148⟩,
  ⟨3522968,3810111⟩,
  ⟨3522927,3810075⟩,
  ⟨3522885,3810038⟩,
  ⟨3522844,3810001⟩,
  ⟨3522803,3809964⟩,
  ⟨3522762,3809927⟩,
  ⟨3522721,3809890⟩,
  ⟨3522680,3809854⟩,
  ⟨3522639,3809817⟩,
  ⟨3522598,3809780⟩,
  ⟨3522557,3809743⟩,
  ⟨3522516,3809706⟩,
  ⟨3522475,3809669⟩,
  ⟨3522433,3809633⟩,
  ⟨3522392,3809596⟩,
  ⟨3522351,3809559⟩,
  ⟨3522310,3809522⟩,
  ⟨3522269,3809485⟩,
  ⟨3522228,3809449⟩,
  ⟨3522187,3809412⟩
]

theorem screenA433200Block13408_13440 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13408 screenA433200Boundary13440 screenA433200Rows13408_13440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 13408 screenA433200Rows13408_13440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows13440_13472 : List CellEndpoint := [
  ⟨3522146,3809375⟩,
  ⟨3522105,3809338⟩,
  ⟨3522064,3809301⟩,
  ⟨3522023,3809265⟩,
  ⟨3521982,3809228⟩,
  ⟨3521941,3809191⟩,
  ⟨3521900,3809154⟩,
  ⟨3521859,3809117⟩,
  ⟨3521817,3809081⟩,
  ⟨3521776,3809044⟩,
  ⟨3521735,3809007⟩,
  ⟨3521694,3808970⟩,
  ⟨3521653,3808934⟩,
  ⟨3521612,3808897⟩,
  ⟨3521571,3808860⟩,
  ⟨3521530,3808823⟩,
  ⟨3521489,3808787⟩,
  ⟨3521448,3808750⟩,
  ⟨3521407,3808713⟩,
  ⟨3521366,3808676⟩,
  ⟨3521325,3808640⟩,
  ⟨3521284,3808603⟩,
  ⟨3521243,3808566⟩,
  ⟨3521202,3808529⟩,
  ⟨3521161,3808493⟩,
  ⟨3521120,3808456⟩,
  ⟨3521079,3808419⟩,
  ⟨3521038,3808382⟩,
  ⟨3520997,3808346⟩,
  ⟨3520956,3808309⟩,
  ⟨3520915,3808272⟩,
  ⟨3520874,3808235⟩
]

theorem screenA433200Block13440_13472 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13440 screenA433200Boundary13472 screenA433200Rows13440_13472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 13440 screenA433200Rows13440_13472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows13472_13504 : List CellEndpoint := [
  ⟨3520833,3808199⟩,
  ⟨3520792,3808162⟩,
  ⟨3520751,3808125⟩,
  ⟨3520710,3808089⟩,
  ⟨3520669,3808052⟩,
  ⟨3520628,3808015⟩,
  ⟨3520587,3807978⟩,
  ⟨3520546,3807942⟩,
  ⟨3520505,3807905⟩,
  ⟨3520464,3807868⟩,
  ⟨3520423,3807832⟩,
  ⟨3520382,3807795⟩,
  ⟨3520341,3807758⟩,
  ⟨3520300,3807722⟩,
  ⟨3520259,3807685⟩,
  ⟨3520218,3807648⟩,
  ⟨3520177,3807612⟩,
  ⟨3520136,3807575⟩,
  ⟨3520095,3807538⟩,
  ⟨3520054,3807502⟩,
  ⟨3520014,3807465⟩,
  ⟨3519973,3807428⟩,
  ⟨3519932,3807392⟩,
  ⟨3519891,3807355⟩,
  ⟨3519850,3807318⟩,
  ⟨3519809,3807282⟩,
  ⟨3519768,3807245⟩,
  ⟨3519727,3807208⟩,
  ⟨3519686,3807172⟩,
  ⟨3519645,3807135⟩,
  ⟨3519604,3807098⟩,
  ⟨3519563,3807062⟩
]

theorem screenA433200Block13472_13504 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13472 screenA433200Boundary13504 screenA433200Rows13472_13504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 13472 screenA433200Rows13472_13504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows13504_13536 : List CellEndpoint := [
  ⟨3519522,3807025⟩,
  ⟨3519481,3806988⟩,
  ⟨3519441,3806952⟩,
  ⟨3519400,3806915⟩,
  ⟨3519359,3806878⟩,
  ⟨3519318,3806842⟩,
  ⟨3519277,3806805⟩,
  ⟨3519236,3806769⟩,
  ⟨3519195,3806732⟩,
  ⟨3519154,3806695⟩,
  ⟨3519113,3806659⟩,
  ⟨3519072,3806622⟩,
  ⟨3519032,3806585⟩,
  ⟨3518991,3806549⟩,
  ⟨3518950,3806512⟩,
  ⟨3518909,3806476⟩,
  ⟨3518868,3806439⟩,
  ⟨3518827,3806402⟩,
  ⟨3518786,3806366⟩,
  ⟨3518745,3806329⟩,
  ⟨3518705,3806293⟩,
  ⟨3518664,3806256⟩,
  ⟨3518623,3806219⟩,
  ⟨3518582,3806183⟩,
  ⟨3518541,3806146⟩,
  ⟨3518500,3806110⟩,
  ⟨3518459,3806073⟩,
  ⟨3518419,3806037⟩,
  ⟨3518378,3806000⟩,
  ⟨3518337,3805963⟩,
  ⟨3518296,3805927⟩,
  ⟨3518255,3805890⟩
]

theorem screenA433200Block13504_13536 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13504 screenA433200Boundary13536 screenA433200Rows13504_13536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 13504 screenA433200Rows13504_13536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows13536_13568 : List CellEndpoint := [
  ⟨3518214,3805854⟩,
  ⟨3518174,3805817⟩,
  ⟨3518133,3805781⟩,
  ⟨3518092,3805744⟩,
  ⟨3518051,3805707⟩,
  ⟨3518010,3805671⟩,
  ⟨3517969,3805634⟩,
  ⟨3517929,3805598⟩,
  ⟨3517888,3805561⟩,
  ⟨3517847,3805525⟩,
  ⟨3517806,3805488⟩,
  ⟨3517765,3805452⟩,
  ⟨3517724,3805415⟩,
  ⟨3517684,3805379⟩,
  ⟨3517643,3805342⟩,
  ⟨3517602,3805305⟩,
  ⟨3517561,3805269⟩,
  ⟨3517520,3805232⟩,
  ⟨3517480,3805196⟩,
  ⟨3517439,3805159⟩,
  ⟨3517398,3805123⟩,
  ⟨3517357,3805086⟩,
  ⟨3517317,3805050⟩,
  ⟨3517276,3805013⟩,
  ⟨3517235,3804977⟩,
  ⟨3517194,3804940⟩,
  ⟨3517153,3804904⟩,
  ⟨3517113,3804867⟩,
  ⟨3517072,3804831⟩,
  ⟨3517031,3804794⟩,
  ⟨3516990,3804758⟩,
  ⟨3516950,3804721⟩
]

theorem screenA433200Block13536_13568 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13536 screenA433200Boundary13568 screenA433200Rows13536_13568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 13536 screenA433200Rows13536_13568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows13568_13600 : List CellEndpoint := [
  ⟨3516909,3804685⟩,
  ⟨3516868,3804648⟩,
  ⟨3516827,3804612⟩,
  ⟨3516786,3804575⟩,
  ⟨3516746,3804539⟩,
  ⟨3516705,3804502⟩,
  ⟨3516664,3804466⟩,
  ⟨3516623,3804429⟩,
  ⟨3516583,3804393⟩,
  ⟨3516542,3804357⟩,
  ⟨3516501,3804320⟩,
  ⟨3516460,3804284⟩,
  ⟨3516420,3804247⟩,
  ⟨3516379,3804211⟩,
  ⟨3516338,3804174⟩,
  ⟨3516298,3804138⟩,
  ⟨3516257,3804101⟩,
  ⟨3516216,3804065⟩,
  ⟨3516175,3804028⟩,
  ⟨3516135,3803992⟩,
  ⟨3516094,3803956⟩,
  ⟨3516053,3803919⟩,
  ⟨3516013,3803883⟩,
  ⟨3515972,3803846⟩,
  ⟨3515931,3803810⟩,
  ⟨3515890,3803773⟩,
  ⟨3515850,3803737⟩,
  ⟨3515809,3803701⟩,
  ⟨3515768,3803664⟩,
  ⟨3515728,3803628⟩,
  ⟨3515687,3803591⟩,
  ⟨3515646,3803555⟩
]

theorem screenA433200Block13568_13600 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13568 screenA433200Boundary13600 screenA433200Rows13568_13600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 13568 screenA433200Rows13568_13600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows13600_13632 : List CellEndpoint := [
  ⟨3515605,3803518⟩,
  ⟨3515565,3803482⟩,
  ⟨3515524,3803446⟩,
  ⟨3515483,3803409⟩,
  ⟨3515443,3803373⟩,
  ⟨3515402,3803336⟩,
  ⟨3515361,3803300⟩,
  ⟨3515321,3803264⟩,
  ⟨3515280,3803227⟩,
  ⟨3515239,3803191⟩,
  ⟨3515199,3803154⟩,
  ⟨3515158,3803118⟩,
  ⟨3515117,3803082⟩,
  ⟨3515077,3803045⟩,
  ⟨3515036,3803009⟩,
  ⟨3514995,3802972⟩,
  ⟨3514955,3802936⟩,
  ⟨3514914,3802900⟩,
  ⟨3514873,3802863⟩,
  ⟨3514833,3802827⟩,
  ⟨3514792,3802791⟩,
  ⟨3514751,3802754⟩,
  ⟨3514711,3802718⟩,
  ⟨3514670,3802682⟩,
  ⟨3514629,3802645⟩,
  ⟨3514589,3802609⟩,
  ⟨3514548,3802572⟩,
  ⟨3514508,3802536⟩,
  ⟨3514467,3802500⟩,
  ⟨3514426,3802463⟩,
  ⟨3514386,3802427⟩,
  ⟨3514345,3802391⟩
]

theorem screenA433200Block13600_13632 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13600 screenA433200Boundary13632 screenA433200Rows13600_13632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 13600 screenA433200Rows13600_13632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows13632_13664 : List CellEndpoint := [
  ⟨3514304,3802354⟩,
  ⟨3514264,3802318⟩,
  ⟨3514223,3802282⟩,
  ⟨3514183,3802245⟩,
  ⟨3514142,3802209⟩,
  ⟨3514101,3802173⟩,
  ⟨3514061,3802136⟩,
  ⟨3514020,3802100⟩,
  ⟨3513980,3802064⟩,
  ⟨3513939,3802027⟩,
  ⟨3513898,3801991⟩,
  ⟨3513858,3801955⟩,
  ⟨3513817,3801919⟩,
  ⟨3513777,3801882⟩,
  ⟨3513736,3801846⟩,
  ⟨3513695,3801810⟩,
  ⟨3513655,3801773⟩,
  ⟨3513614,3801737⟩,
  ⟨3513574,3801701⟩,
  ⟨3513533,3801664⟩,
  ⟨3513492,3801628⟩,
  ⟨3513452,3801592⟩,
  ⟨3513411,3801556⟩,
  ⟨3513371,3801519⟩,
  ⟨3513330,3801483⟩,
  ⟨3513290,3801447⟩,
  ⟨3513249,3801410⟩,
  ⟨3513209,3801374⟩,
  ⟨3513168,3801338⟩,
  ⟨3513127,3801302⟩,
  ⟨3513087,3801265⟩,
  ⟨3513046,3801229⟩
]

theorem screenA433200Block13632_13664 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13632 screenA433200Boundary13664 screenA433200Rows13632_13664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 13632 screenA433200Rows13632_13664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows13664_13696 : List CellEndpoint := [
  ⟨3513006,3801193⟩,
  ⟨3512965,3801157⟩,
  ⟨3512925,3801120⟩,
  ⟨3512884,3801084⟩,
  ⟨3512844,3801048⟩,
  ⟨3512803,3801012⟩,
  ⟨3512763,3800975⟩,
  ⟨3512722,3800939⟩,
  ⟨3512682,3800903⟩,
  ⟨3512641,3800867⟩,
  ⟨3512601,3800830⟩,
  ⟨3512560,3800794⟩,
  ⟨3512519,3800758⟩,
  ⟨3512479,3800722⟩,
  ⟨3512438,3800685⟩,
  ⟨3512398,3800649⟩,
  ⟨3512357,3800613⟩,
  ⟨3512317,3800577⟩,
  ⟨3512276,3800540⟩,
  ⟨3512236,3800504⟩,
  ⟨3512195,3800468⟩,
  ⟨3512155,3800432⟩,
  ⟨3512114,3800396⟩,
  ⟨3512074,3800359⟩,
  ⟨3512034,3800323⟩,
  ⟨3511993,3800287⟩,
  ⟨3511953,3800251⟩,
  ⟨3511912,3800215⟩,
  ⟨3511872,3800178⟩,
  ⟨3511831,3800142⟩,
  ⟨3511791,3800106⟩,
  ⟨3511750,3800070⟩
]

theorem screenA433200Block13664_13696 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13664 screenA433200Boundary13696 screenA433200Rows13664_13696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 13664 screenA433200Rows13664_13696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows13696_13728 : List CellEndpoint := [
  ⟨3511710,3800034⟩,
  ⟨3511669,3799997⟩,
  ⟨3511629,3799961⟩,
  ⟨3511588,3799925⟩,
  ⟨3511548,3799889⟩,
  ⟨3511507,3799853⟩,
  ⟨3511467,3799817⟩,
  ⟨3511426,3799780⟩,
  ⟨3511386,3799744⟩,
  ⟨3511346,3799708⟩,
  ⟨3511305,3799672⟩,
  ⟨3511265,3799636⟩,
  ⟨3511224,3799600⟩,
  ⟨3511184,3799563⟩,
  ⟨3511143,3799527⟩,
  ⟨3511103,3799491⟩,
  ⟨3511062,3799455⟩,
  ⟨3511022,3799419⟩,
  ⟨3510982,3799383⟩,
  ⟨3510941,3799346⟩,
  ⟨3510901,3799310⟩,
  ⟨3510860,3799274⟩,
  ⟨3510820,3799238⟩,
  ⟨3510780,3799202⟩,
  ⟨3510739,3799166⟩,
  ⟨3510699,3799130⟩,
  ⟨3510658,3799094⟩,
  ⟨3510618,3799057⟩,
  ⟨3510577,3799021⟩,
  ⟨3510537,3798985⟩,
  ⟨3510497,3798949⟩,
  ⟨3510456,3798913⟩
]

theorem screenA433200Block13696_13728 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13696 screenA433200Boundary13728 screenA433200Rows13696_13728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 13696 screenA433200Rows13696_13728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows13728_13760 : List CellEndpoint := [
  ⟨3510416,3798877⟩,
  ⟨3510375,3798841⟩,
  ⟨3510335,3798805⟩,
  ⟨3510295,3798769⟩,
  ⟨3510254,3798732⟩,
  ⟨3510214,3798696⟩,
  ⟨3510174,3798660⟩,
  ⟨3510133,3798624⟩,
  ⟨3510093,3798588⟩,
  ⟨3510052,3798552⟩,
  ⟨3510012,3798516⟩,
  ⟨3509972,3798480⟩,
  ⟨3509931,3798444⟩,
  ⟨3509891,3798408⟩,
  ⟨3509851,3798371⟩,
  ⟨3509810,3798335⟩,
  ⟨3509770,3798299⟩,
  ⟨3509729,3798263⟩,
  ⟨3509689,3798227⟩,
  ⟨3509649,3798191⟩,
  ⟨3509608,3798155⟩,
  ⟨3509568,3798119⟩,
  ⟨3509528,3798083⟩,
  ⟨3509487,3798047⟩,
  ⟨3509447,3798011⟩,
  ⟨3509407,3797975⟩,
  ⟨3509366,3797939⟩,
  ⟨3509326,3797903⟩,
  ⟨3509286,3797867⟩,
  ⟨3509245,3797831⟩,
  ⟨3509205,3797794⟩,
  ⟨3509165,3797758⟩
]

theorem screenA433200Block13728_13760 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13728 screenA433200Boundary13760 screenA433200Rows13728_13760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 13728 screenA433200Rows13728_13760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows13760_13792 : List CellEndpoint := [
  ⟨3509124,3797722⟩,
  ⟨3509084,3797686⟩,
  ⟨3509044,3797650⟩,
  ⟨3509003,3797614⟩,
  ⟨3508963,3797578⟩,
  ⟨3508923,3797542⟩,
  ⟨3508882,3797506⟩,
  ⟨3508842,3797470⟩,
  ⟨3508802,3797434⟩,
  ⟨3508762,3797398⟩,
  ⟨3508721,3797362⟩,
  ⟨3508681,3797326⟩,
  ⟨3508641,3797290⟩,
  ⟨3508600,3797254⟩,
  ⟨3508560,3797218⟩,
  ⟨3508520,3797182⟩,
  ⟨3508479,3797146⟩,
  ⟨3508439,3797110⟩,
  ⟨3508399,3797074⟩,
  ⟨3508359,3797038⟩,
  ⟨3508318,3797002⟩,
  ⟨3508278,3796966⟩,
  ⟨3508238,3796930⟩,
  ⟨3508197,3796894⟩,
  ⟨3508157,3796858⟩,
  ⟨3508117,3796822⟩,
  ⟨3508077,3796786⟩,
  ⟨3508036,3796750⟩,
  ⟨3507996,3796714⟩,
  ⟨3507956,3796678⟩,
  ⟨3507916,3796642⟩,
  ⟨3507875,3796606⟩
]

theorem screenA433200Block13760_13792 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13760 screenA433200Boundary13792 screenA433200Rows13760_13792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 13760 screenA433200Rows13760_13792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows13792_13824 : List CellEndpoint := [
  ⟨3507835,3796570⟩,
  ⟨3507795,3796534⟩,
  ⟨3507755,3796498⟩,
  ⟨3507714,3796462⟩,
  ⟨3507674,3796427⟩,
  ⟨3507634,3796391⟩,
  ⟨3507594,3796355⟩,
  ⟨3507553,3796319⟩,
  ⟨3507513,3796283⟩,
  ⟨3507473,3796247⟩,
  ⟨3507433,3796211⟩,
  ⟨3507392,3796175⟩,
  ⟨3507352,3796139⟩,
  ⟨3507312,3796103⟩,
  ⟨3507272,3796067⟩,
  ⟨3507232,3796031⟩,
  ⟨3507191,3795995⟩,
  ⟨3507151,3795959⟩,
  ⟨3507111,3795923⟩,
  ⟨3507071,3795887⟩,
  ⟨3507031,3795852⟩,
  ⟨3506990,3795816⟩,
  ⟨3506950,3795780⟩,
  ⟨3506910,3795744⟩,
  ⟨3506870,3795708⟩,
  ⟨3506830,3795672⟩,
  ⟨3506789,3795636⟩,
  ⟨3506749,3795600⟩,
  ⟨3506709,3795564⟩,
  ⟨3506669,3795528⟩,
  ⟨3506629,3795492⟩,
  ⟨3506588,3795457⟩
]

theorem screenA433200Block13792_13824 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13792 screenA433200Boundary13824 screenA433200Rows13792_13824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 13792 screenA433200Rows13792_13824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows13312_13376 : List CellEndpoint := screenA433200Rows13312_13344++screenA433200Rows13344_13376
theorem screenA433200Block13312_13376 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13312 screenA433200Boundary13376 screenA433200Rows13312_13376 :=
  screenA433200Block13312_13344.append screenA433200Block13344_13376

def screenA433200Rows13376_13440 : List CellEndpoint := screenA433200Rows13376_13408++screenA433200Rows13408_13440
theorem screenA433200Block13376_13440 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13376 screenA433200Boundary13440 screenA433200Rows13376_13440 :=
  screenA433200Block13376_13408.append screenA433200Block13408_13440

def screenA433200Rows13312_13440 : List CellEndpoint := screenA433200Rows13312_13376++screenA433200Rows13376_13440
theorem screenA433200Block13312_13440 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13312 screenA433200Boundary13440 screenA433200Rows13312_13440 :=
  screenA433200Block13312_13376.append screenA433200Block13376_13440

def screenA433200Rows13440_13504 : List CellEndpoint := screenA433200Rows13440_13472++screenA433200Rows13472_13504
theorem screenA433200Block13440_13504 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13440 screenA433200Boundary13504 screenA433200Rows13440_13504 :=
  screenA433200Block13440_13472.append screenA433200Block13472_13504

def screenA433200Rows13504_13568 : List CellEndpoint := screenA433200Rows13504_13536++screenA433200Rows13536_13568
theorem screenA433200Block13504_13568 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13504 screenA433200Boundary13568 screenA433200Rows13504_13568 :=
  screenA433200Block13504_13536.append screenA433200Block13536_13568

def screenA433200Rows13440_13568 : List CellEndpoint := screenA433200Rows13440_13504++screenA433200Rows13504_13568
theorem screenA433200Block13440_13568 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13440 screenA433200Boundary13568 screenA433200Rows13440_13568 :=
  screenA433200Block13440_13504.append screenA433200Block13504_13568

def screenA433200Rows13312_13568 : List CellEndpoint := screenA433200Rows13312_13440++screenA433200Rows13440_13568
theorem screenA433200Block13312_13568 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13312 screenA433200Boundary13568 screenA433200Rows13312_13568 :=
  screenA433200Block13312_13440.append screenA433200Block13440_13568

def screenA433200Rows13568_13632 : List CellEndpoint := screenA433200Rows13568_13600++screenA433200Rows13600_13632
theorem screenA433200Block13568_13632 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13568 screenA433200Boundary13632 screenA433200Rows13568_13632 :=
  screenA433200Block13568_13600.append screenA433200Block13600_13632

def screenA433200Rows13632_13696 : List CellEndpoint := screenA433200Rows13632_13664++screenA433200Rows13664_13696
theorem screenA433200Block13632_13696 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13632 screenA433200Boundary13696 screenA433200Rows13632_13696 :=
  screenA433200Block13632_13664.append screenA433200Block13664_13696

def screenA433200Rows13568_13696 : List CellEndpoint := screenA433200Rows13568_13632++screenA433200Rows13632_13696
theorem screenA433200Block13568_13696 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13568 screenA433200Boundary13696 screenA433200Rows13568_13696 :=
  screenA433200Block13568_13632.append screenA433200Block13632_13696

def screenA433200Rows13696_13760 : List CellEndpoint := screenA433200Rows13696_13728++screenA433200Rows13728_13760
theorem screenA433200Block13696_13760 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13696 screenA433200Boundary13760 screenA433200Rows13696_13760 :=
  screenA433200Block13696_13728.append screenA433200Block13728_13760

def screenA433200Rows13760_13824 : List CellEndpoint := screenA433200Rows13760_13792++screenA433200Rows13792_13824
theorem screenA433200Block13760_13824 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13760 screenA433200Boundary13824 screenA433200Rows13760_13824 :=
  screenA433200Block13760_13792.append screenA433200Block13792_13824

def screenA433200Rows13696_13824 : List CellEndpoint := screenA433200Rows13696_13760++screenA433200Rows13760_13824
theorem screenA433200Block13696_13824 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13696 screenA433200Boundary13824 screenA433200Rows13696_13824 :=
  screenA433200Block13696_13760.append screenA433200Block13760_13824

def screenA433200Rows13568_13824 : List CellEndpoint := screenA433200Rows13568_13696++screenA433200Rows13696_13824
theorem screenA433200Block13568_13824 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13568 screenA433200Boundary13824 screenA433200Rows13568_13824 :=
  screenA433200Block13568_13696.append screenA433200Block13696_13824

def screenA433200Rows13312_13824 : List CellEndpoint := screenA433200Rows13312_13568++screenA433200Rows13568_13824
theorem screenA433200Block13312_13824 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13312 screenA433200Boundary13824 screenA433200Rows13312_13824 :=
  screenA433200Block13312_13568.append screenA433200Block13568_13824

end V8.RealModel.ScreenGrid
