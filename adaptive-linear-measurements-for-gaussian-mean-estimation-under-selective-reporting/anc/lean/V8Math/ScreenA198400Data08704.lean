import V8Math.ScreenA198400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA198400Rows08704_08736 : List CellEndpoint := [
  ⟨3538115,3819602⟩,
  ⟨3538054,3819545⟩,
  ⟨3537992,3819489⟩,
  ⟨3537931,3819432⟩,
  ⟨3537870,3819375⟩,
  ⟨3537808,3819319⟩,
  ⟨3537747,3819262⟩,
  ⟨3537686,3819205⟩,
  ⟨3537624,3819149⟩,
  ⟨3537563,3819092⟩,
  ⟨3537501,3819036⟩,
  ⟨3537440,3818979⟩,
  ⟨3537379,3818922⟩,
  ⟨3537317,3818866⟩,
  ⟨3537256,3818809⟩,
  ⟨3537195,3818752⟩,
  ⟨3537134,3818696⟩,
  ⟨3537072,3818639⟩,
  ⟨3537011,3818583⟩,
  ⟨3536950,3818526⟩,
  ⟨3536888,3818470⟩,
  ⟨3536827,3818413⟩,
  ⟨3536766,3818356⟩,
  ⟨3536705,3818300⟩,
  ⟨3536643,3818243⟩,
  ⟨3536582,3818187⟩,
  ⟨3536521,3818130⟩,
  ⟨3536459,3818074⟩,
  ⟨3536398,3818017⟩,
  ⟨3536337,3817961⟩,
  ⟨3536276,3817904⟩,
  ⟨3536215,3817848⟩
]

theorem screenA198400Block08704_08736 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08704 screenA198400Boundary08736 screenA198400Rows08704_08736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 8704 screenA198400Rows08704_08736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows08736_08768 : List CellEndpoint := [
  ⟨3536153,3817791⟩,
  ⟨3536092,3817735⟩,
  ⟨3536031,3817678⟩,
  ⟨3535970,3817622⟩,
  ⟨3535909,3817565⟩,
  ⟨3535847,3817509⟩,
  ⟨3535786,3817452⟩,
  ⟨3535725,3817396⟩,
  ⟨3535664,3817339⟩,
  ⟨3535603,3817283⟩,
  ⟨3535542,3817227⟩,
  ⟨3535480,3817170⟩,
  ⟨3535419,3817114⟩,
  ⟨3535358,3817057⟩,
  ⟨3535297,3817001⟩,
  ⟨3535236,3816944⟩,
  ⟨3535175,3816888⟩,
  ⟨3535114,3816832⟩,
  ⟨3535052,3816775⟩,
  ⟨3534991,3816719⟩,
  ⟨3534930,3816662⟩,
  ⟨3534869,3816606⟩,
  ⟨3534808,3816550⟩,
  ⟨3534747,3816493⟩,
  ⟨3534686,3816437⟩,
  ⟨3534625,3816381⟩,
  ⟨3534564,3816324⟩,
  ⟨3534503,3816268⟩,
  ⟨3534442,3816212⟩,
  ⟨3534381,3816155⟩,
  ⟨3534320,3816099⟩,
  ⟨3534259,3816043⟩
]

theorem screenA198400Block08736_08768 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08736 screenA198400Boundary08768 screenA198400Rows08736_08768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 8736 screenA198400Rows08736_08768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows08768_08800 : List CellEndpoint := [
  ⟨3534198,3815986⟩,
  ⟨3534136,3815930⟩,
  ⟨3534075,3815874⟩,
  ⟨3534014,3815817⟩,
  ⟨3533953,3815761⟩,
  ⟨3533892,3815705⟩,
  ⟨3533831,3815648⟩,
  ⟨3533770,3815592⟩,
  ⟨3533709,3815536⟩,
  ⟨3533649,3815480⟩,
  ⟨3533588,3815423⟩,
  ⟨3533527,3815367⟩,
  ⟨3533466,3815311⟩,
  ⟨3533405,3815255⟩,
  ⟨3533344,3815198⟩,
  ⟨3533283,3815142⟩,
  ⟨3533222,3815086⟩,
  ⟨3533161,3815030⟩,
  ⟨3533100,3814973⟩,
  ⟨3533039,3814917⟩,
  ⟨3532978,3814861⟩,
  ⟨3532917,3814805⟩,
  ⟨3532856,3814749⟩,
  ⟨3532795,3814692⟩,
  ⟨3532734,3814636⟩,
  ⟨3532674,3814580⟩,
  ⟨3532613,3814524⟩,
  ⟨3532552,3814468⟩,
  ⟨3532491,3814412⟩,
  ⟨3532430,3814355⟩,
  ⟨3532369,3814299⟩,
  ⟨3532308,3814243⟩
]

theorem screenA198400Block08768_08800 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08768 screenA198400Boundary08800 screenA198400Rows08768_08800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 8768 screenA198400Rows08768_08800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows08800_08832 : List CellEndpoint := [
  ⟨3532247,3814187⟩,
  ⟨3532187,3814131⟩,
  ⟨3532126,3814075⟩,
  ⟨3532065,3814019⟩,
  ⟨3532004,3813963⟩,
  ⟨3531943,3813906⟩,
  ⟨3531882,3813850⟩,
  ⟨3531822,3813794⟩,
  ⟨3531761,3813738⟩,
  ⟨3531700,3813682⟩,
  ⟨3531639,3813626⟩,
  ⟨3531578,3813570⟩,
  ⟨3531518,3813514⟩,
  ⟨3531457,3813458⟩,
  ⟨3531396,3813402⟩,
  ⟨3531335,3813346⟩,
  ⟨3531275,3813290⟩,
  ⟨3531214,3813234⟩,
  ⟨3531153,3813178⟩,
  ⟨3531092,3813122⟩,
  ⟨3531032,3813065⟩,
  ⟨3530971,3813009⟩,
  ⟨3530910,3812953⟩,
  ⟨3530849,3812897⟩,
  ⟨3530789,3812841⟩,
  ⟨3530728,3812785⟩,
  ⟨3530667,3812729⟩,
  ⟨3530607,3812673⟩,
  ⟨3530546,3812618⟩,
  ⟨3530485,3812562⟩,
  ⟨3530424,3812506⟩,
  ⟨3530364,3812450⟩
]

theorem screenA198400Block08800_08832 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08800 screenA198400Boundary08832 screenA198400Rows08800_08832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 8800 screenA198400Rows08800_08832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows08832_08864 : List CellEndpoint := [
  ⟨3530303,3812394⟩,
  ⟨3530242,3812338⟩,
  ⟨3530182,3812282⟩,
  ⟨3530121,3812226⟩,
  ⟨3530060,3812170⟩,
  ⟨3530000,3812114⟩,
  ⟨3529939,3812058⟩,
  ⟨3529879,3812002⟩,
  ⟨3529818,3811946⟩,
  ⟨3529757,3811890⟩,
  ⟨3529697,3811834⟩,
  ⟨3529636,3811778⟩,
  ⟨3529575,3811723⟩,
  ⟨3529515,3811667⟩,
  ⟨3529454,3811611⟩,
  ⟨3529394,3811555⟩,
  ⟨3529333,3811499⟩,
  ⟨3529272,3811443⟩,
  ⟨3529212,3811387⟩,
  ⟨3529151,3811332⟩,
  ⟨3529091,3811276⟩,
  ⟨3529030,3811220⟩,
  ⟨3528970,3811164⟩,
  ⟨3528909,3811108⟩,
  ⟨3528849,3811052⟩,
  ⟨3528788,3810997⟩,
  ⟨3528728,3810941⟩,
  ⟨3528667,3810885⟩,
  ⟨3528606,3810829⟩,
  ⟨3528546,3810773⟩,
  ⟨3528485,3810718⟩,
  ⟨3528425,3810662⟩
]

theorem screenA198400Block08832_08864 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08832 screenA198400Boundary08864 screenA198400Rows08832_08864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 8832 screenA198400Rows08832_08864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows08864_08896 : List CellEndpoint := [
  ⟨3528364,3810606⟩,
  ⟨3528304,3810550⟩,
  ⟨3528244,3810494⟩,
  ⟨3528183,3810439⟩,
  ⟨3528123,3810383⟩,
  ⟨3528062,3810327⟩,
  ⟨3528002,3810271⟩,
  ⟨3527941,3810216⟩,
  ⟨3527881,3810160⟩,
  ⟨3527820,3810104⟩,
  ⟨3527760,3810049⟩,
  ⟨3527699,3809993⟩,
  ⟨3527639,3809937⟩,
  ⟨3527579,3809881⟩,
  ⟨3527518,3809826⟩,
  ⟨3527458,3809770⟩,
  ⟨3527397,3809714⟩,
  ⟨3527337,3809659⟩,
  ⟨3527277,3809603⟩,
  ⟨3527216,3809547⟩,
  ⟨3527156,3809492⟩,
  ⟨3527095,3809436⟩,
  ⟨3527035,3809380⟩,
  ⟨3526975,3809325⟩,
  ⟨3526914,3809269⟩,
  ⟨3526854,3809213⟩,
  ⟨3526794,3809158⟩,
  ⟨3526733,3809102⟩,
  ⟨3526673,3809046⟩,
  ⟨3526613,3808991⟩,
  ⟨3526552,3808935⟩,
  ⟨3526492,3808880⟩
]

theorem screenA198400Block08864_08896 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08864 screenA198400Boundary08896 screenA198400Rows08864_08896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 8864 screenA198400Rows08864_08896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows08896_08928 : List CellEndpoint := [
  ⟨3526432,3808824⟩,
  ⟨3526371,3808768⟩,
  ⟨3526311,3808713⟩,
  ⟨3526251,3808657⟩,
  ⟨3526190,3808602⟩,
  ⟨3526130,3808546⟩,
  ⟨3526070,3808491⟩,
  ⟨3526010,3808435⟩,
  ⟨3525949,3808379⟩,
  ⟨3525889,3808324⟩,
  ⟨3525829,3808268⟩,
  ⟨3525769,3808213⟩,
  ⟨3525708,3808157⟩,
  ⟨3525648,3808102⟩,
  ⟨3525588,3808046⟩,
  ⟨3525528,3807991⟩,
  ⟨3525467,3807935⟩,
  ⟨3525407,3807880⟩,
  ⟨3525347,3807824⟩,
  ⟨3525287,3807769⟩,
  ⟨3525227,3807713⟩,
  ⟨3525166,3807658⟩,
  ⟨3525106,3807602⟩,
  ⟨3525046,3807547⟩,
  ⟨3524986,3807491⟩,
  ⟨3524926,3807436⟩,
  ⟨3524865,3807380⟩,
  ⟨3524805,3807325⟩,
  ⟨3524745,3807269⟩,
  ⟨3524685,3807214⟩,
  ⟨3524625,3807159⟩,
  ⟨3524565,3807103⟩
]

theorem screenA198400Block08896_08928 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08896 screenA198400Boundary08928 screenA198400Rows08896_08928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 8896 screenA198400Rows08896_08928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows08928_08960 : List CellEndpoint := [
  ⟨3524505,3807048⟩,
  ⟨3524444,3806992⟩,
  ⟨3524384,3806937⟩,
  ⟨3524324,3806881⟩,
  ⟨3524264,3806826⟩,
  ⟨3524204,3806771⟩,
  ⟨3524144,3806715⟩,
  ⟨3524084,3806660⟩,
  ⟨3524024,3806605⟩,
  ⟨3523963,3806549⟩,
  ⟨3523903,3806494⟩,
  ⟨3523843,3806438⟩,
  ⟨3523783,3806383⟩,
  ⟨3523723,3806328⟩,
  ⟨3523663,3806272⟩,
  ⟨3523603,3806217⟩,
  ⟨3523543,3806162⟩,
  ⟨3523483,3806106⟩,
  ⟨3523423,3806051⟩,
  ⟨3523363,3805996⟩,
  ⟨3523303,3805940⟩,
  ⟨3523243,3805885⟩,
  ⟨3523183,3805830⟩,
  ⟨3523123,3805774⟩,
  ⟨3523063,3805719⟩,
  ⟨3523003,3805664⟩,
  ⟨3522943,3805609⟩,
  ⟨3522883,3805553⟩,
  ⟨3522823,3805498⟩,
  ⟨3522763,3805443⟩,
  ⟨3522703,3805388⟩,
  ⟨3522643,3805332⟩
]

theorem screenA198400Block08928_08960 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08928 screenA198400Boundary08960 screenA198400Rows08928_08960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 8928 screenA198400Rows08928_08960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows08960_08992 : List CellEndpoint := [
  ⟨3522583,3805277⟩,
  ⟨3522523,3805222⟩,
  ⟨3522463,3805167⟩,
  ⟨3522403,3805111⟩,
  ⟨3522343,3805056⟩,
  ⟨3522283,3805001⟩,
  ⟨3522223,3804946⟩,
  ⟨3522163,3804890⟩,
  ⟨3522103,3804835⟩,
  ⟨3522043,3804780⟩,
  ⟨3521983,3804725⟩,
  ⟨3521923,3804670⟩,
  ⟨3521864,3804614⟩,
  ⟨3521804,3804559⟩,
  ⟨3521744,3804504⟩,
  ⟨3521684,3804449⟩,
  ⟨3521624,3804394⟩,
  ⟨3521564,3804339⟩,
  ⟨3521504,3804283⟩,
  ⟨3521444,3804228⟩,
  ⟨3521384,3804173⟩,
  ⟨3521325,3804118⟩,
  ⟨3521265,3804063⟩,
  ⟨3521205,3804008⟩,
  ⟨3521145,3803953⟩,
  ⟨3521085,3803898⟩,
  ⟨3521025,3803842⟩,
  ⟨3520966,3803787⟩,
  ⟨3520906,3803732⟩,
  ⟨3520846,3803677⟩,
  ⟨3520786,3803622⟩,
  ⟨3520726,3803567⟩
]

theorem screenA198400Block08960_08992 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08960 screenA198400Boundary08992 screenA198400Rows08960_08992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 8960 screenA198400Rows08960_08992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows08992_09024 : List CellEndpoint := [
  ⟨3520667,3803512⟩,
  ⟨3520607,3803457⟩,
  ⟨3520547,3803402⟩,
  ⟨3520487,3803347⟩,
  ⟨3520427,3803292⟩,
  ⟨3520368,3803237⟩,
  ⟨3520308,3803182⟩,
  ⟨3520248,3803127⟩,
  ⟨3520188,3803072⟩,
  ⟨3520129,3803016⟩,
  ⟨3520069,3802961⟩,
  ⟨3520009,3802906⟩,
  ⟨3519949,3802851⟩,
  ⟨3519890,3802796⟩,
  ⟨3519830,3802741⟩,
  ⟨3519770,3802686⟩,
  ⟨3519711,3802631⟩,
  ⟨3519651,3802576⟩,
  ⟨3519591,3802521⟩,
  ⟨3519532,3802467⟩,
  ⟨3519472,3802412⟩,
  ⟨3519412,3802357⟩,
  ⟨3519353,3802302⟩,
  ⟨3519293,3802247⟩,
  ⟨3519233,3802192⟩,
  ⟨3519174,3802137⟩,
  ⟨3519114,3802082⟩,
  ⟨3519054,3802027⟩,
  ⟨3518995,3801972⟩,
  ⟨3518935,3801917⟩,
  ⟨3518875,3801862⟩,
  ⟨3518816,3801807⟩
]

theorem screenA198400Block08992_09024 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08992 screenA198400Boundary09024 screenA198400Rows08992_09024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 8992 screenA198400Rows08992_09024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows09024_09056 : List CellEndpoint := [
  ⟨3518756,3801752⟩,
  ⟨3518697,3801697⟩,
  ⟨3518637,3801643⟩,
  ⟨3518577,3801588⟩,
  ⟨3518518,3801533⟩,
  ⟨3518458,3801478⟩,
  ⟨3518399,3801423⟩,
  ⟨3518339,3801368⟩,
  ⟨3518279,3801313⟩,
  ⟨3518220,3801258⟩,
  ⟨3518160,3801204⟩,
  ⟨3518101,3801149⟩,
  ⟨3518041,3801094⟩,
  ⟨3517982,3801039⟩,
  ⟨3517922,3800984⟩,
  ⟨3517863,3800929⟩,
  ⟨3517803,3800875⟩,
  ⟨3517744,3800820⟩,
  ⟨3517684,3800765⟩,
  ⟨3517624,3800710⟩,
  ⟨3517565,3800655⟩,
  ⟨3517505,3800601⟩,
  ⟨3517446,3800546⟩,
  ⟨3517386,3800491⟩,
  ⟨3517327,3800436⟩,
  ⟨3517267,3800382⟩,
  ⟨3517208,3800327⟩,
  ⟨3517148,3800272⟩,
  ⟨3517089,3800217⟩,
  ⟨3517030,3800162⟩,
  ⟨3516970,3800108⟩,
  ⟨3516911,3800053⟩
]

theorem screenA198400Block09024_09056 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09024 screenA198400Boundary09056 screenA198400Rows09024_09056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 9024 screenA198400Rows09024_09056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows09056_09088 : List CellEndpoint := [
  ⟨3516851,3799998⟩,
  ⟨3516792,3799944⟩,
  ⟨3516732,3799889⟩,
  ⟨3516673,3799834⟩,
  ⟨3516613,3799779⟩,
  ⟨3516554,3799725⟩,
  ⟨3516495,3799670⟩,
  ⟨3516435,3799615⟩,
  ⟨3516376,3799561⟩,
  ⟨3516316,3799506⟩,
  ⟨3516257,3799451⟩,
  ⟨3516198,3799397⟩,
  ⟨3516138,3799342⟩,
  ⟨3516079,3799287⟩,
  ⟨3516019,3799233⟩,
  ⟨3515960,3799178⟩,
  ⟨3515901,3799123⟩,
  ⟨3515841,3799069⟩,
  ⟨3515782,3799014⟩,
  ⟨3515723,3798959⟩,
  ⟨3515663,3798905⟩,
  ⟨3515604,3798850⟩,
  ⟨3515544,3798796⟩,
  ⟨3515485,3798741⟩,
  ⟨3515426,3798686⟩,
  ⟨3515367,3798632⟩,
  ⟨3515307,3798577⟩,
  ⟨3515248,3798523⟩,
  ⟨3515189,3798468⟩,
  ⟨3515129,3798413⟩,
  ⟨3515070,3798359⟩,
  ⟨3515011,3798304⟩
]

theorem screenA198400Block09056_09088 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09056 screenA198400Boundary09088 screenA198400Rows09056_09088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 9056 screenA198400Rows09056_09088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows09088_09120 : List CellEndpoint := [
  ⟨3514951,3798250⟩,
  ⟨3514892,3798195⟩,
  ⟨3514833,3798141⟩,
  ⟨3514774,3798086⟩,
  ⟨3514714,3798031⟩,
  ⟨3514655,3797977⟩,
  ⟨3514596,3797922⟩,
  ⟨3514537,3797868⟩,
  ⟨3514477,3797813⟩,
  ⟨3514418,3797759⟩,
  ⟨3514359,3797704⟩,
  ⟨3514300,3797650⟩,
  ⟨3514240,3797595⟩,
  ⟨3514181,3797541⟩,
  ⟨3514122,3797486⟩,
  ⟨3514063,3797432⟩,
  ⟨3514004,3797377⟩,
  ⟨3513944,3797323⟩,
  ⟨3513885,3797268⟩,
  ⟨3513826,3797214⟩,
  ⟨3513767,3797160⟩,
  ⟨3513708,3797105⟩,
  ⟨3513649,3797051⟩,
  ⟨3513589,3796996⟩,
  ⟨3513530,3796942⟩,
  ⟨3513471,3796887⟩,
  ⟨3513412,3796833⟩,
  ⟨3513353,3796779⟩,
  ⟨3513294,3796724⟩,
  ⟨3513235,3796670⟩,
  ⟨3513175,3796615⟩,
  ⟨3513116,3796561⟩
]

theorem screenA198400Block09088_09120 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09088 screenA198400Boundary09120 screenA198400Rows09088_09120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 9088 screenA198400Rows09088_09120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows09120_09152 : List CellEndpoint := [
  ⟨3513057,3796507⟩,
  ⟨3512998,3796452⟩,
  ⟨3512939,3796398⟩,
  ⟨3512880,3796343⟩,
  ⟨3512821,3796289⟩,
  ⟨3512762,3796235⟩,
  ⟨3512703,3796180⟩,
  ⟨3512644,3796126⟩,
  ⟨3512584,3796072⟩,
  ⟨3512525,3796017⟩,
  ⟨3512466,3795963⟩,
  ⟨3512407,3795909⟩,
  ⟨3512348,3795854⟩,
  ⟨3512289,3795800⟩,
  ⟨3512230,3795746⟩,
  ⟨3512171,3795691⟩,
  ⟨3512112,3795637⟩,
  ⟨3512053,3795583⟩,
  ⟨3511994,3795528⟩,
  ⟨3511935,3795474⟩,
  ⟨3511876,3795420⟩,
  ⟨3511817,3795365⟩,
  ⟨3511758,3795311⟩,
  ⟨3511699,3795257⟩,
  ⟨3511640,3795203⟩,
  ⟨3511581,3795148⟩,
  ⟨3511522,3795094⟩,
  ⟨3511463,3795040⟩,
  ⟨3511404,3794986⟩,
  ⟨3511345,3794931⟩,
  ⟨3511286,3794877⟩,
  ⟨3511227,3794823⟩
]

theorem screenA198400Block09120_09152 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09120 screenA198400Boundary09152 screenA198400Rows09120_09152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 9120 screenA198400Rows09120_09152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows09152_09184 : List CellEndpoint := [
  ⟨3511169,3794769⟩,
  ⟨3511110,3794715⟩,
  ⟨3511051,3794660⟩,
  ⟨3510992,3794606⟩,
  ⟨3510933,3794552⟩,
  ⟨3510874,3794498⟩,
  ⟨3510815,3794444⟩,
  ⟨3510756,3794389⟩,
  ⟨3510697,3794335⟩,
  ⟨3510638,3794281⟩,
  ⟨3510579,3794227⟩,
  ⟨3510520,3794173⟩,
  ⟨3510462,3794118⟩,
  ⟨3510403,3794064⟩,
  ⟨3510344,3794010⟩,
  ⟨3510285,3793956⟩,
  ⟨3510226,3793902⟩,
  ⟨3510167,3793848⟩,
  ⟨3510108,3793794⟩,
  ⟨3510049,3793739⟩,
  ⟨3509991,3793685⟩,
  ⟨3509932,3793631⟩,
  ⟨3509873,3793577⟩,
  ⟨3509814,3793523⟩,
  ⟨3509755,3793469⟩,
  ⟨3509696,3793415⟩,
  ⟨3509638,3793361⟩,
  ⟨3509579,3793307⟩,
  ⟨3509520,3793253⟩,
  ⟨3509461,3793199⟩,
  ⟨3509402,3793144⟩,
  ⟨3509344,3793090⟩
]

theorem screenA198400Block09152_09184 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09152 screenA198400Boundary09184 screenA198400Rows09152_09184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 9152 screenA198400Rows09152_09184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows09184_09216 : List CellEndpoint := [
  ⟨3509285,3793036⟩,
  ⟨3509226,3792982⟩,
  ⟨3509167,3792928⟩,
  ⟨3509109,3792874⟩,
  ⟨3509050,3792820⟩,
  ⟨3508991,3792766⟩,
  ⟨3508932,3792712⟩,
  ⟨3508873,3792658⟩,
  ⟨3508815,3792604⟩,
  ⟨3508756,3792550⟩,
  ⟨3508697,3792496⟩,
  ⟨3508639,3792442⟩,
  ⟨3508580,3792388⟩,
  ⟨3508521,3792334⟩,
  ⟨3508462,3792280⟩,
  ⟨3508404,3792226⟩,
  ⟨3508345,3792172⟩,
  ⟨3508286,3792118⟩,
  ⟨3508228,3792064⟩,
  ⟨3508169,3792010⟩,
  ⟨3508110,3791956⟩,
  ⟨3508052,3791902⟩,
  ⟨3507993,3791848⟩,
  ⟨3507934,3791794⟩,
  ⟨3507876,3791741⟩,
  ⟨3507817,3791687⟩,
  ⟨3507758,3791633⟩,
  ⟨3507700,3791579⟩,
  ⟨3507641,3791525⟩,
  ⟨3507582,3791471⟩,
  ⟨3507524,3791417⟩,
  ⟨3507465,3791363⟩
]

theorem screenA198400Block09184_09216 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09184 screenA198400Boundary09216 screenA198400Rows09184_09216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 9184 screenA198400Rows09184_09216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows08704_08768 : List CellEndpoint := screenA198400Rows08704_08736++screenA198400Rows08736_08768
theorem screenA198400Block08704_08768 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08704 screenA198400Boundary08768 screenA198400Rows08704_08768 :=
  screenA198400Block08704_08736.append screenA198400Block08736_08768

def screenA198400Rows08768_08832 : List CellEndpoint := screenA198400Rows08768_08800++screenA198400Rows08800_08832
theorem screenA198400Block08768_08832 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08768 screenA198400Boundary08832 screenA198400Rows08768_08832 :=
  screenA198400Block08768_08800.append screenA198400Block08800_08832

def screenA198400Rows08704_08832 : List CellEndpoint := screenA198400Rows08704_08768++screenA198400Rows08768_08832
theorem screenA198400Block08704_08832 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08704 screenA198400Boundary08832 screenA198400Rows08704_08832 :=
  screenA198400Block08704_08768.append screenA198400Block08768_08832

def screenA198400Rows08832_08896 : List CellEndpoint := screenA198400Rows08832_08864++screenA198400Rows08864_08896
theorem screenA198400Block08832_08896 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08832 screenA198400Boundary08896 screenA198400Rows08832_08896 :=
  screenA198400Block08832_08864.append screenA198400Block08864_08896

def screenA198400Rows08896_08960 : List CellEndpoint := screenA198400Rows08896_08928++screenA198400Rows08928_08960
theorem screenA198400Block08896_08960 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08896 screenA198400Boundary08960 screenA198400Rows08896_08960 :=
  screenA198400Block08896_08928.append screenA198400Block08928_08960

def screenA198400Rows08832_08960 : List CellEndpoint := screenA198400Rows08832_08896++screenA198400Rows08896_08960
theorem screenA198400Block08832_08960 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08832 screenA198400Boundary08960 screenA198400Rows08832_08960 :=
  screenA198400Block08832_08896.append screenA198400Block08896_08960

def screenA198400Rows08704_08960 : List CellEndpoint := screenA198400Rows08704_08832++screenA198400Rows08832_08960
theorem screenA198400Block08704_08960 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08704 screenA198400Boundary08960 screenA198400Rows08704_08960 :=
  screenA198400Block08704_08832.append screenA198400Block08832_08960

def screenA198400Rows08960_09024 : List CellEndpoint := screenA198400Rows08960_08992++screenA198400Rows08992_09024
theorem screenA198400Block08960_09024 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08960 screenA198400Boundary09024 screenA198400Rows08960_09024 :=
  screenA198400Block08960_08992.append screenA198400Block08992_09024

def screenA198400Rows09024_09088 : List CellEndpoint := screenA198400Rows09024_09056++screenA198400Rows09056_09088
theorem screenA198400Block09024_09088 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09024 screenA198400Boundary09088 screenA198400Rows09024_09088 :=
  screenA198400Block09024_09056.append screenA198400Block09056_09088

def screenA198400Rows08960_09088 : List CellEndpoint := screenA198400Rows08960_09024++screenA198400Rows09024_09088
theorem screenA198400Block08960_09088 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08960 screenA198400Boundary09088 screenA198400Rows08960_09088 :=
  screenA198400Block08960_09024.append screenA198400Block09024_09088

def screenA198400Rows09088_09152 : List CellEndpoint := screenA198400Rows09088_09120++screenA198400Rows09120_09152
theorem screenA198400Block09088_09152 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09088 screenA198400Boundary09152 screenA198400Rows09088_09152 :=
  screenA198400Block09088_09120.append screenA198400Block09120_09152

def screenA198400Rows09152_09216 : List CellEndpoint := screenA198400Rows09152_09184++screenA198400Rows09184_09216
theorem screenA198400Block09152_09216 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09152 screenA198400Boundary09216 screenA198400Rows09152_09216 :=
  screenA198400Block09152_09184.append screenA198400Block09184_09216

def screenA198400Rows09088_09216 : List CellEndpoint := screenA198400Rows09088_09152++screenA198400Rows09152_09216
theorem screenA198400Block09088_09216 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09088 screenA198400Boundary09216 screenA198400Rows09088_09216 :=
  screenA198400Block09088_09152.append screenA198400Block09152_09216

def screenA198400Rows08960_09216 : List CellEndpoint := screenA198400Rows08960_09088++screenA198400Rows09088_09216
theorem screenA198400Block08960_09216 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08960 screenA198400Boundary09216 screenA198400Rows08960_09216 :=
  screenA198400Block08960_09088.append screenA198400Block09088_09216

def screenA198400Rows08704_09216 : List CellEndpoint := screenA198400Rows08704_08960++screenA198400Rows08960_09216
theorem screenA198400Block08704_09216 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08704 screenA198400Boundary09216 screenA198400Rows08704_09216 :=
  screenA198400Block08704_08960.append screenA198400Block08960_09216

end V8.RealModel.ScreenGrid
