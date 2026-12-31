import V8Math.ScreenA353500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA353500Rows11776_11808 : List CellEndpoint := [
  ⟨3536459,3819550⟩,
  ⟨3536413,3819508⟩,
  ⟨3536367,3819466⟩,
  ⟨3536321,3819425⟩,
  ⟨3536275,3819383⟩,
  ⟨3536229,3819341⟩,
  ⟨3536183,3819299⟩,
  ⟨3536138,3819257⟩,
  ⟨3536092,3819215⟩,
  ⟨3536046,3819173⟩,
  ⟨3536000,3819131⟩,
  ⟨3535954,3819090⟩,
  ⟨3535908,3819048⟩,
  ⟨3535862,3819006⟩,
  ⟨3535816,3818964⟩,
  ⟨3535770,3818922⟩,
  ⟨3535725,3818880⟩,
  ⟨3535679,3818838⟩,
  ⟨3535633,3818797⟩,
  ⟨3535587,3818755⟩,
  ⟨3535541,3818713⟩,
  ⟨3535495,3818671⟩,
  ⟨3535449,3818629⟩,
  ⟨3535404,3818587⟩,
  ⟨3535358,3818546⟩,
  ⟨3535312,3818504⟩,
  ⟨3535266,3818462⟩,
  ⟨3535220,3818420⟩,
  ⟨3535174,3818378⟩,
  ⟨3535129,3818337⟩,
  ⟨3535083,3818295⟩,
  ⟨3535037,3818253⟩
]

theorem screenA353500Block11776_11808 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11776 screenA353500Boundary11808 screenA353500Rows11776_11808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 11776 screenA353500Rows11776_11808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows11808_11840 : List CellEndpoint := [
  ⟨3534991,3818211⟩,
  ⟨3534945,3818169⟩,
  ⟨3534900,3818128⟩,
  ⟨3534854,3818086⟩,
  ⟨3534808,3818044⟩,
  ⟨3534762,3818002⟩,
  ⟨3534716,3817960⟩,
  ⟨3534670,3817919⟩,
  ⟨3534625,3817877⟩,
  ⟨3534579,3817835⟩,
  ⟨3534533,3817793⟩,
  ⟨3534487,3817752⟩,
  ⟨3534442,3817710⟩,
  ⟨3534396,3817668⟩,
  ⟨3534350,3817626⟩,
  ⟨3534304,3817585⟩,
  ⟨3534258,3817543⟩,
  ⟨3534213,3817501⟩,
  ⟨3534167,3817459⟩,
  ⟨3534121,3817418⟩,
  ⟨3534075,3817376⟩,
  ⟨3534030,3817334⟩,
  ⟨3533984,3817292⟩,
  ⟨3533938,3817251⟩,
  ⟨3533892,3817209⟩,
  ⟨3533847,3817167⟩,
  ⟨3533801,3817126⟩,
  ⟨3533755,3817084⟩,
  ⟨3533709,3817042⟩,
  ⟨3533664,3817000⟩,
  ⟨3533618,3816959⟩,
  ⟨3533572,3816917⟩
]

theorem screenA353500Block11808_11840 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11808 screenA353500Boundary11840 screenA353500Rows11808_11840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 11808 screenA353500Rows11808_11840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows11840_11872 : List CellEndpoint := [
  ⟨3533527,3816875⟩,
  ⟨3533481,3816834⟩,
  ⟨3533435,3816792⟩,
  ⟨3533389,3816750⟩,
  ⟨3533344,3816709⟩,
  ⟨3533298,3816667⟩,
  ⟨3533252,3816625⟩,
  ⟨3533207,3816584⟩,
  ⟨3533161,3816542⟩,
  ⟨3533115,3816500⟩,
  ⟨3533070,3816459⟩,
  ⟨3533024,3816417⟩,
  ⟨3532978,3816375⟩,
  ⟨3532932,3816334⟩,
  ⟨3532887,3816292⟩,
  ⟨3532841,3816250⟩,
  ⟨3532795,3816209⟩,
  ⟨3532750,3816167⟩,
  ⟨3532704,3816125⟩,
  ⟨3532658,3816084⟩,
  ⟨3532613,3816042⟩,
  ⟨3532567,3816000⟩,
  ⟨3532521,3815959⟩,
  ⟨3532476,3815917⟩,
  ⟨3532430,3815876⟩,
  ⟨3532385,3815834⟩,
  ⟨3532339,3815792⟩,
  ⟨3532293,3815751⟩,
  ⟨3532248,3815709⟩,
  ⟨3532202,3815668⟩,
  ⟨3532156,3815626⟩,
  ⟨3532111,3815584⟩
]

theorem screenA353500Block11840_11872 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11840 screenA353500Boundary11872 screenA353500Rows11840_11872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 11840 screenA353500Rows11840_11872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows11872_11904 : List CellEndpoint := [
  ⟨3532065,3815543⟩,
  ⟨3532019,3815501⟩,
  ⟨3531974,3815460⟩,
  ⟨3531928,3815418⟩,
  ⟨3531883,3815376⟩,
  ⟨3531837,3815335⟩,
  ⟨3531791,3815293⟩,
  ⟨3531746,3815252⟩,
  ⟨3531700,3815210⟩,
  ⟨3531655,3815168⟩,
  ⟨3531609,3815127⟩,
  ⟨3531563,3815085⟩,
  ⟨3531518,3815044⟩,
  ⟨3531472,3815002⟩,
  ⟨3531427,3814961⟩,
  ⟨3531381,3814919⟩,
  ⟨3531335,3814878⟩,
  ⟨3531290,3814836⟩,
  ⟨3531244,3814795⟩,
  ⟨3531199,3814753⟩,
  ⟨3531153,3814711⟩,
  ⟨3531108,3814670⟩,
  ⟨3531062,3814628⟩,
  ⟨3531017,3814587⟩,
  ⟨3530971,3814545⟩,
  ⟨3530925,3814504⟩,
  ⟨3530880,3814462⟩,
  ⟨3530834,3814421⟩,
  ⟨3530789,3814379⟩,
  ⟨3530743,3814338⟩,
  ⟨3530698,3814296⟩,
  ⟨3530652,3814255⟩
]

theorem screenA353500Block11872_11904 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11872 screenA353500Boundary11904 screenA353500Rows11872_11904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 11872 screenA353500Rows11872_11904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows11904_11936 : List CellEndpoint := [
  ⟨3530607,3814213⟩,
  ⟨3530561,3814172⟩,
  ⟨3530516,3814130⟩,
  ⟨3530470,3814089⟩,
  ⟨3530425,3814047⟩,
  ⟨3530379,3814006⟩,
  ⟨3530334,3813964⟩,
  ⟨3530288,3813923⟩,
  ⟨3530242,3813881⟩,
  ⟨3530197,3813840⟩,
  ⟨3530151,3813798⟩,
  ⟨3530106,3813757⟩,
  ⟨3530060,3813716⟩,
  ⟨3530015,3813674⟩,
  ⟨3529970,3813633⟩,
  ⟨3529924,3813591⟩,
  ⟨3529879,3813550⟩,
  ⟨3529833,3813508⟩,
  ⟨3529788,3813467⟩,
  ⟨3529742,3813425⟩,
  ⟨3529697,3813384⟩,
  ⟨3529651,3813343⟩,
  ⟨3529606,3813301⟩,
  ⟨3529560,3813260⟩,
  ⟨3529515,3813218⟩,
  ⟨3529469,3813177⟩,
  ⟨3529424,3813135⟩,
  ⟨3529378,3813094⟩,
  ⟨3529333,3813053⟩,
  ⟨3529288,3813011⟩,
  ⟨3529242,3812970⟩,
  ⟨3529197,3812928⟩
]

theorem screenA353500Block11904_11936 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11904 screenA353500Boundary11936 screenA353500Rows11904_11936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 11904 screenA353500Rows11904_11936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows11936_11968 : List CellEndpoint := [
  ⟨3529151,3812887⟩,
  ⟨3529106,3812846⟩,
  ⟨3529060,3812804⟩,
  ⟨3529015,3812763⟩,
  ⟨3528970,3812721⟩,
  ⟨3528924,3812680⟩,
  ⟨3528879,3812639⟩,
  ⟨3528833,3812597⟩,
  ⟨3528788,3812556⟩,
  ⟨3528743,3812514⟩,
  ⟨3528697,3812473⟩,
  ⟨3528652,3812432⟩,
  ⟨3528606,3812390⟩,
  ⟨3528561,3812349⟩,
  ⟨3528516,3812308⟩,
  ⟨3528470,3812266⟩,
  ⟨3528425,3812225⟩,
  ⟨3528379,3812184⟩,
  ⟨3528334,3812142⟩,
  ⟨3528289,3812101⟩,
  ⟨3528243,3812060⟩,
  ⟨3528198,3812018⟩,
  ⟨3528153,3811977⟩,
  ⟨3528107,3811936⟩,
  ⟨3528062,3811894⟩,
  ⟨3528017,3811853⟩,
  ⟨3527971,3811812⟩,
  ⟨3527926,3811770⟩,
  ⟨3527881,3811729⟩,
  ⟨3527835,3811688⟩,
  ⟨3527790,3811646⟩,
  ⟨3527744,3811605⟩
]

theorem screenA353500Block11936_11968 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11936 screenA353500Boundary11968 screenA353500Rows11936_11968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 11936 screenA353500Rows11936_11968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows11968_12000 : List CellEndpoint := [
  ⟨3527699,3811564⟩,
  ⟨3527654,3811522⟩,
  ⟨3527609,3811481⟩,
  ⟨3527563,3811440⟩,
  ⟨3527518,3811399⟩,
  ⟨3527473,3811357⟩,
  ⟨3527427,3811316⟩,
  ⟨3527382,3811275⟩,
  ⟨3527337,3811233⟩,
  ⟨3527291,3811192⟩,
  ⟨3527246,3811151⟩,
  ⟨3527201,3811110⟩,
  ⟨3527155,3811068⟩,
  ⟨3527110,3811027⟩,
  ⟨3527065,3810986⟩,
  ⟨3527020,3810945⟩,
  ⟨3526974,3810903⟩,
  ⟨3526929,3810862⟩,
  ⟨3526884,3810821⟩,
  ⟨3526838,3810780⟩,
  ⟨3526793,3810738⟩,
  ⟨3526748,3810697⟩,
  ⟨3526703,3810656⟩,
  ⟨3526657,3810615⟩,
  ⟨3526612,3810573⟩,
  ⟨3526567,3810532⟩,
  ⟨3526522,3810491⟩,
  ⟨3526476,3810450⟩,
  ⟨3526431,3810409⟩,
  ⟨3526386,3810367⟩,
  ⟨3526341,3810326⟩,
  ⟨3526295,3810285⟩
]

theorem screenA353500Block11968_12000 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11968 screenA353500Boundary12000 screenA353500Rows11968_12000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 11968 screenA353500Rows11968_12000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows12000_12032 : List CellEndpoint := [
  ⟨3526250,3810244⟩,
  ⟨3526205,3810203⟩,
  ⟨3526160,3810161⟩,
  ⟨3526114,3810120⟩,
  ⟨3526069,3810079⟩,
  ⟨3526024,3810038⟩,
  ⟨3525979,3809997⟩,
  ⟨3525934,3809955⟩,
  ⟨3525888,3809914⟩,
  ⟨3525843,3809873⟩,
  ⟨3525798,3809832⟩,
  ⟨3525753,3809791⟩,
  ⟨3525707,3809750⟩,
  ⟨3525662,3809708⟩,
  ⟨3525617,3809667⟩,
  ⟨3525572,3809626⟩,
  ⟨3525527,3809585⟩,
  ⟨3525481,3809544⟩,
  ⟨3525436,3809503⟩,
  ⟨3525391,3809461⟩,
  ⟨3525346,3809420⟩,
  ⟨3525301,3809379⟩,
  ⟨3525256,3809338⟩,
  ⟨3525210,3809297⟩,
  ⟨3525165,3809256⟩,
  ⟨3525120,3809215⟩,
  ⟨3525075,3809173⟩,
  ⟨3525030,3809132⟩,
  ⟨3524985,3809091⟩,
  ⟨3524939,3809050⟩,
  ⟨3524894,3809009⟩,
  ⟨3524849,3808968⟩
]

theorem screenA353500Block12000_12032 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12000 screenA353500Boundary12032 screenA353500Rows12000_12032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 12000 screenA353500Rows12000_12032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows12032_12064 : List CellEndpoint := [
  ⟨3524804,3808927⟩,
  ⟨3524759,3808886⟩,
  ⟨3524714,3808845⟩,
  ⟨3524668,3808803⟩,
  ⟨3524623,3808762⟩,
  ⟨3524578,3808721⟩,
  ⟨3524533,3808680⟩,
  ⟨3524488,3808639⟩,
  ⟨3524443,3808598⟩,
  ⟨3524398,3808557⟩,
  ⟨3524353,3808516⟩,
  ⟨3524307,3808475⟩,
  ⟨3524262,3808434⟩,
  ⟨3524217,3808393⟩,
  ⟨3524172,3808352⟩,
  ⟨3524127,3808311⟩,
  ⟨3524082,3808269⟩,
  ⟨3524037,3808228⟩,
  ⟨3523992,3808187⟩,
  ⟨3523947,3808146⟩,
  ⟨3523902,3808105⟩,
  ⟨3523857,3808064⟩,
  ⟨3523811,3808023⟩,
  ⟨3523766,3807982⟩,
  ⟨3523721,3807941⟩,
  ⟨3523676,3807900⟩,
  ⟨3523631,3807859⟩,
  ⟨3523586,3807818⟩,
  ⟨3523541,3807777⟩,
  ⟨3523496,3807736⟩,
  ⟨3523451,3807695⟩,
  ⟨3523406,3807654⟩
]

theorem screenA353500Block12032_12064 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12032 screenA353500Boundary12064 screenA353500Rows12032_12064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 12032 screenA353500Rows12032_12064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows12064_12096 : List CellEndpoint := [
  ⟨3523361,3807613⟩,
  ⟨3523316,3807572⟩,
  ⟨3523271,3807531⟩,
  ⟨3523226,3807490⟩,
  ⟨3523181,3807449⟩,
  ⟨3523136,3807408⟩,
  ⟨3523091,3807367⟩,
  ⟨3523046,3807326⟩,
  ⟨3523001,3807285⟩,
  ⟨3522956,3807244⟩,
  ⟨3522910,3807203⟩,
  ⟨3522865,3807162⟩,
  ⟨3522820,3807121⟩,
  ⟨3522775,3807080⟩,
  ⟨3522730,3807039⟩,
  ⟨3522685,3806998⟩,
  ⟨3522640,3806957⟩,
  ⟨3522595,3806916⟩,
  ⟨3522550,3806875⟩,
  ⟨3522505,3806834⟩,
  ⟨3522460,3806793⟩,
  ⟨3522416,3806752⟩,
  ⟨3522371,3806711⟩,
  ⟨3522326,3806671⟩,
  ⟨3522281,3806630⟩,
  ⟨3522236,3806589⟩,
  ⟨3522191,3806548⟩,
  ⟨3522146,3806507⟩,
  ⟨3522101,3806466⟩,
  ⟨3522056,3806425⟩,
  ⟨3522011,3806384⟩,
  ⟨3521966,3806343⟩
]

theorem screenA353500Block12064_12096 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12064 screenA353500Boundary12096 screenA353500Rows12064_12096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 12064 screenA353500Rows12064_12096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows12096_12128 : List CellEndpoint := [
  ⟨3521921,3806302⟩,
  ⟨3521876,3806261⟩,
  ⟨3521831,3806220⟩,
  ⟨3521786,3806179⟩,
  ⟨3521741,3806139⟩,
  ⟨3521696,3806098⟩,
  ⟨3521651,3806057⟩,
  ⟨3521606,3806016⟩,
  ⟨3521561,3805975⟩,
  ⟨3521516,3805934⟩,
  ⟨3521472,3805893⟩,
  ⟨3521427,3805852⟩,
  ⟨3521382,3805811⟩,
  ⟨3521337,3805771⟩,
  ⟨3521292,3805730⟩,
  ⟨3521247,3805689⟩,
  ⟨3521202,3805648⟩,
  ⟨3521157,3805607⟩,
  ⟨3521112,3805566⟩,
  ⟨3521067,3805525⟩,
  ⟨3521022,3805485⟩,
  ⟨3520978,3805444⟩,
  ⟨3520933,3805403⟩,
  ⟨3520888,3805362⟩,
  ⟨3520843,3805321⟩,
  ⟨3520798,3805280⟩,
  ⟨3520753,3805239⟩,
  ⟨3520708,3805199⟩,
  ⟨3520663,3805158⟩,
  ⟨3520618,3805117⟩,
  ⟨3520574,3805076⟩,
  ⟨3520529,3805035⟩
]

theorem screenA353500Block12096_12128 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12096 screenA353500Boundary12128 screenA353500Rows12096_12128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 12096 screenA353500Rows12096_12128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows12128_12160 : List CellEndpoint := [
  ⟨3520484,3804994⟩,
  ⟨3520439,3804954⟩,
  ⟨3520394,3804913⟩,
  ⟨3520349,3804872⟩,
  ⟨3520304,3804831⟩,
  ⟨3520260,3804790⟩,
  ⟨3520215,3804750⟩,
  ⟨3520170,3804709⟩,
  ⟨3520125,3804668⟩,
  ⟨3520080,3804627⟩,
  ⟨3520035,3804586⟩,
  ⟨3519990,3804546⟩,
  ⟨3519946,3804505⟩,
  ⟨3519901,3804464⟩,
  ⟨3519856,3804423⟩,
  ⟨3519811,3804383⟩,
  ⟨3519766,3804342⟩,
  ⟨3519722,3804301⟩,
  ⟨3519677,3804260⟩,
  ⟨3519632,3804219⟩,
  ⟨3519587,3804179⟩,
  ⟨3519542,3804138⟩,
  ⟨3519498,3804097⟩,
  ⟨3519453,3804056⟩,
  ⟨3519408,3804016⟩,
  ⟨3519363,3803975⟩,
  ⟨3519318,3803934⟩,
  ⟨3519274,3803893⟩,
  ⟨3519229,3803853⟩,
  ⟨3519184,3803812⟩,
  ⟨3519139,3803771⟩,
  ⟨3519094,3803731⟩
]

theorem screenA353500Block12128_12160 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12128 screenA353500Boundary12160 screenA353500Rows12128_12160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 12128 screenA353500Rows12128_12160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows12160_12192 : List CellEndpoint := [
  ⟨3519050,3803690⟩,
  ⟨3519005,3803649⟩,
  ⟨3518960,3803608⟩,
  ⟨3518915,3803568⟩,
  ⟨3518871,3803527⟩,
  ⟨3518826,3803486⟩,
  ⟨3518781,3803446⟩,
  ⟨3518736,3803405⟩,
  ⟨3518692,3803364⟩,
  ⟨3518647,3803323⟩,
  ⟨3518602,3803283⟩,
  ⟨3518557,3803242⟩,
  ⟨3518513,3803201⟩,
  ⟨3518468,3803161⟩,
  ⟨3518423,3803120⟩,
  ⟨3518378,3803079⟩,
  ⟨3518334,3803039⟩,
  ⟨3518289,3802998⟩,
  ⟨3518244,3802957⟩,
  ⟨3518200,3802917⟩,
  ⟨3518155,3802876⟩,
  ⟨3518110,3802835⟩,
  ⟨3518066,3802795⟩,
  ⟨3518021,3802754⟩,
  ⟨3517976,3802713⟩,
  ⟨3517931,3802673⟩,
  ⟨3517887,3802632⟩,
  ⟨3517842,3802591⟩,
  ⟨3517797,3802551⟩,
  ⟨3517753,3802510⟩,
  ⟨3517708,3802469⟩,
  ⟨3517663,3802429⟩
]

theorem screenA353500Block12160_12192 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12160 screenA353500Boundary12192 screenA353500Rows12160_12192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 12160 screenA353500Rows12160_12192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows12192_12224 : List CellEndpoint := [
  ⟨3517619,3802388⟩,
  ⟨3517574,3802348⟩,
  ⟨3517529,3802307⟩,
  ⟨3517485,3802266⟩,
  ⟨3517440,3802226⟩,
  ⟨3517395,3802185⟩,
  ⟨3517351,3802144⟩,
  ⟨3517306,3802104⟩,
  ⟨3517261,3802063⟩,
  ⟨3517217,3802023⟩,
  ⟨3517172,3801982⟩,
  ⟨3517127,3801941⟩,
  ⟨3517083,3801901⟩,
  ⟨3517038,3801860⟩,
  ⟨3516993,3801820⟩,
  ⟨3516949,3801779⟩,
  ⟨3516904,3801739⟩,
  ⟨3516860,3801698⟩,
  ⟨3516815,3801657⟩,
  ⟨3516770,3801617⟩,
  ⟨3516726,3801576⟩,
  ⟨3516681,3801536⟩,
  ⟨3516637,3801495⟩,
  ⟨3516592,3801455⟩,
  ⟨3516547,3801414⟩,
  ⟨3516503,3801373⟩,
  ⟨3516458,3801333⟩,
  ⟨3516414,3801292⟩,
  ⟨3516369,3801252⟩,
  ⟨3516324,3801211⟩,
  ⟨3516280,3801171⟩,
  ⟨3516235,3801130⟩
]

theorem screenA353500Block12192_12224 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12192 screenA353500Boundary12224 screenA353500Rows12192_12224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 12192 screenA353500Rows12192_12224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows12224_12256 : List CellEndpoint := [
  ⟨3516191,3801090⟩,
  ⟨3516146,3801049⟩,
  ⟨3516101,3801009⟩,
  ⟨3516057,3800968⟩,
  ⟨3516012,3800927⟩,
  ⟨3515968,3800887⟩,
  ⟨3515923,3800846⟩,
  ⟨3515879,3800806⟩,
  ⟨3515834,3800765⟩,
  ⟨3515789,3800725⟩,
  ⟨3515745,3800684⟩,
  ⟨3515700,3800644⟩,
  ⟨3515656,3800603⟩,
  ⟨3515611,3800563⟩,
  ⟨3515567,3800522⟩,
  ⟨3515522,3800482⟩,
  ⟨3515478,3800441⟩,
  ⟨3515433,3800401⟩,
  ⟨3515389,3800360⟩,
  ⟨3515344,3800320⟩,
  ⟨3515299,3800279⟩,
  ⟨3515255,3800239⟩,
  ⟨3515210,3800199⟩,
  ⟨3515166,3800158⟩,
  ⟨3515121,3800118⟩,
  ⟨3515077,3800077⟩,
  ⟨3515032,3800037⟩,
  ⟨3514988,3799996⟩,
  ⟨3514943,3799956⟩,
  ⟨3514899,3799915⟩,
  ⟨3514854,3799875⟩,
  ⟨3514810,3799834⟩
]

theorem screenA353500Block12224_12256 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12224 screenA353500Boundary12256 screenA353500Rows12224_12256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 12224 screenA353500Rows12224_12256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows12256_12288 : List CellEndpoint := [
  ⟨3514765,3799794⟩,
  ⟨3514721,3799754⟩,
  ⟨3514676,3799713⟩,
  ⟨3514632,3799673⟩,
  ⟨3514587,3799632⟩,
  ⟨3514543,3799592⟩,
  ⟨3514498,3799551⟩,
  ⟨3514454,3799511⟩,
  ⟨3514409,3799471⟩,
  ⟨3514365,3799430⟩,
  ⟨3514320,3799390⟩,
  ⟨3514276,3799349⟩,
  ⟨3514232,3799309⟩,
  ⟨3514187,3799268⟩,
  ⟨3514143,3799228⟩,
  ⟨3514098,3799188⟩,
  ⟨3514054,3799147⟩,
  ⟨3514009,3799107⟩,
  ⟨3513965,3799066⟩,
  ⟨3513920,3799026⟩,
  ⟨3513876,3798986⟩,
  ⟨3513832,3798945⟩,
  ⟨3513787,3798905⟩,
  ⟨3513743,3798865⟩,
  ⟨3513698,3798824⟩,
  ⟨3513654,3798784⟩,
  ⟨3513609,3798743⟩,
  ⟨3513565,3798703⟩,
  ⟨3513521,3798663⟩,
  ⟨3513476,3798622⟩,
  ⟨3513432,3798582⟩,
  ⟨3513387,3798542⟩
]

theorem screenA353500Block12256_12288 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12256 screenA353500Boundary12288 screenA353500Rows12256_12288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 12256 screenA353500Rows12256_12288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows11776_11840 : List CellEndpoint := screenA353500Rows11776_11808++screenA353500Rows11808_11840
theorem screenA353500Block11776_11840 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11776 screenA353500Boundary11840 screenA353500Rows11776_11840 :=
  screenA353500Block11776_11808.append screenA353500Block11808_11840

def screenA353500Rows11840_11904 : List CellEndpoint := screenA353500Rows11840_11872++screenA353500Rows11872_11904
theorem screenA353500Block11840_11904 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11840 screenA353500Boundary11904 screenA353500Rows11840_11904 :=
  screenA353500Block11840_11872.append screenA353500Block11872_11904

def screenA353500Rows11776_11904 : List CellEndpoint := screenA353500Rows11776_11840++screenA353500Rows11840_11904
theorem screenA353500Block11776_11904 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11776 screenA353500Boundary11904 screenA353500Rows11776_11904 :=
  screenA353500Block11776_11840.append screenA353500Block11840_11904

def screenA353500Rows11904_11968 : List CellEndpoint := screenA353500Rows11904_11936++screenA353500Rows11936_11968
theorem screenA353500Block11904_11968 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11904 screenA353500Boundary11968 screenA353500Rows11904_11968 :=
  screenA353500Block11904_11936.append screenA353500Block11936_11968

def screenA353500Rows11968_12032 : List CellEndpoint := screenA353500Rows11968_12000++screenA353500Rows12000_12032
theorem screenA353500Block11968_12032 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11968 screenA353500Boundary12032 screenA353500Rows11968_12032 :=
  screenA353500Block11968_12000.append screenA353500Block12000_12032

def screenA353500Rows11904_12032 : List CellEndpoint := screenA353500Rows11904_11968++screenA353500Rows11968_12032
theorem screenA353500Block11904_12032 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11904 screenA353500Boundary12032 screenA353500Rows11904_12032 :=
  screenA353500Block11904_11968.append screenA353500Block11968_12032

def screenA353500Rows11776_12032 : List CellEndpoint := screenA353500Rows11776_11904++screenA353500Rows11904_12032
theorem screenA353500Block11776_12032 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11776 screenA353500Boundary12032 screenA353500Rows11776_12032 :=
  screenA353500Block11776_11904.append screenA353500Block11904_12032

def screenA353500Rows12032_12096 : List CellEndpoint := screenA353500Rows12032_12064++screenA353500Rows12064_12096
theorem screenA353500Block12032_12096 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12032 screenA353500Boundary12096 screenA353500Rows12032_12096 :=
  screenA353500Block12032_12064.append screenA353500Block12064_12096

def screenA353500Rows12096_12160 : List CellEndpoint := screenA353500Rows12096_12128++screenA353500Rows12128_12160
theorem screenA353500Block12096_12160 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12096 screenA353500Boundary12160 screenA353500Rows12096_12160 :=
  screenA353500Block12096_12128.append screenA353500Block12128_12160

def screenA353500Rows12032_12160 : List CellEndpoint := screenA353500Rows12032_12096++screenA353500Rows12096_12160
theorem screenA353500Block12032_12160 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12032 screenA353500Boundary12160 screenA353500Rows12032_12160 :=
  screenA353500Block12032_12096.append screenA353500Block12096_12160

def screenA353500Rows12160_12224 : List CellEndpoint := screenA353500Rows12160_12192++screenA353500Rows12192_12224
theorem screenA353500Block12160_12224 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12160 screenA353500Boundary12224 screenA353500Rows12160_12224 :=
  screenA353500Block12160_12192.append screenA353500Block12192_12224

def screenA353500Rows12224_12288 : List CellEndpoint := screenA353500Rows12224_12256++screenA353500Rows12256_12288
theorem screenA353500Block12224_12288 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12224 screenA353500Boundary12288 screenA353500Rows12224_12288 :=
  screenA353500Block12224_12256.append screenA353500Block12256_12288

def screenA353500Rows12160_12288 : List CellEndpoint := screenA353500Rows12160_12224++screenA353500Rows12224_12288
theorem screenA353500Block12160_12288 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12160 screenA353500Boundary12288 screenA353500Rows12160_12288 :=
  screenA353500Block12160_12224.append screenA353500Block12224_12288

def screenA353500Rows12032_12288 : List CellEndpoint := screenA353500Rows12032_12160++screenA353500Rows12160_12288
theorem screenA353500Block12032_12288 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12032 screenA353500Boundary12288 screenA353500Rows12032_12288 :=
  screenA353500Block12032_12160.append screenA353500Block12160_12288

def screenA353500Rows11776_12288 : List CellEndpoint := screenA353500Rows11776_12032++screenA353500Rows12032_12288
theorem screenA353500Block11776_12288 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11776 screenA353500Boundary12288 screenA353500Rows11776_12288 :=
  screenA353500Block11776_12032.append screenA353500Block12032_12288

end V8.RealModel.ScreenGrid
