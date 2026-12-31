import V8Math.ScreenA433200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA433200Rows10240_10272 : List CellEndpoint := [
  ⟨3667924,3941795⟩,
  ⟨3667873,3941748⟩,
  ⟨3667822,3941701⟩,
  ⟨3667771,3941654⟩,
  ⟨3667720,3941607⟩,
  ⟨3667669,3941560⟩,
  ⟨3667618,3941514⟩,
  ⟨3667567,3941467⟩,
  ⟨3667516,3941420⟩,
  ⟨3667466,3941373⟩,
  ⟨3667415,3941326⟩,
  ⟨3667364,3941280⟩,
  ⟨3667313,3941233⟩,
  ⟨3667262,3941186⟩,
  ⟨3667211,3941139⟩,
  ⟨3667161,3941092⟩,
  ⟨3667110,3941046⟩,
  ⟨3667059,3940999⟩,
  ⟨3667008,3940952⟩,
  ⟨3666957,3940905⟩,
  ⟨3666906,3940859⟩,
  ⟨3666856,3940812⟩,
  ⟨3666805,3940765⟩,
  ⟨3666754,3940718⟩,
  ⟨3666703,3940672⟩,
  ⟨3666652,3940625⟩,
  ⟨3666601,3940578⟩,
  ⟨3666551,3940531⟩,
  ⟨3666500,3940485⟩,
  ⟨3666449,3940438⟩,
  ⟨3666398,3940391⟩,
  ⟨3666348,3940345⟩
]

theorem screenA433200Block10240_10272 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10240 screenA433200Boundary10272 screenA433200Rows10240_10272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 10240 screenA433200Rows10240_10272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows10272_10304 : List CellEndpoint := [
  ⟨3666297,3940298⟩,
  ⟨3666246,3940251⟩,
  ⟨3666195,3940204⟩,
  ⟨3666144,3940158⟩,
  ⟨3666094,3940111⟩,
  ⟨3666043,3940064⟩,
  ⟨3665992,3940018⟩,
  ⟨3665941,3939971⟩,
  ⟨3665891,3939924⟩,
  ⟨3665840,3939878⟩,
  ⟨3665789,3939831⟩,
  ⟨3665738,3939784⟩,
  ⟨3665688,3939738⟩,
  ⟨3665637,3939691⟩,
  ⟨3665586,3939644⟩,
  ⟨3665536,3939598⟩,
  ⟨3665485,3939551⟩,
  ⟨3665434,3939504⟩,
  ⟨3665383,3939458⟩,
  ⟨3665333,3939411⟩,
  ⟨3665282,3939365⟩,
  ⟨3665231,3939318⟩,
  ⟨3665181,3939271⟩,
  ⟨3665130,3939225⟩,
  ⟨3665079,3939178⟩,
  ⟨3665029,3939132⟩,
  ⟨3664978,3939085⟩,
  ⟨3664927,3939038⟩,
  ⟨3664877,3938992⟩,
  ⟨3664826,3938945⟩,
  ⟨3664775,3938899⟩,
  ⟨3664725,3938852⟩
]

theorem screenA433200Block10272_10304 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10272 screenA433200Boundary10304 screenA433200Rows10272_10304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 10272 screenA433200Rows10272_10304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows10304_10336 : List CellEndpoint := [
  ⟨3664674,3938805⟩,
  ⟨3664623,3938759⟩,
  ⟨3664573,3938712⟩,
  ⟨3664522,3938666⟩,
  ⟨3664472,3938619⟩,
  ⟨3664421,3938573⟩,
  ⟨3664370,3938526⟩,
  ⟨3664320,3938479⟩,
  ⟨3664269,3938433⟩,
  ⟨3664218,3938386⟩,
  ⟨3664168,3938340⟩,
  ⟨3664117,3938293⟩,
  ⟨3664067,3938247⟩,
  ⟨3664016,3938200⟩,
  ⟨3663965,3938154⟩,
  ⟨3663915,3938107⟩,
  ⟨3663864,3938061⟩,
  ⟨3663814,3938014⟩,
  ⟨3663763,3937968⟩,
  ⟨3663713,3937921⟩,
  ⟨3663662,3937875⟩,
  ⟨3663611,3937828⟩,
  ⟨3663561,3937782⟩,
  ⟨3663510,3937735⟩,
  ⟨3663460,3937689⟩,
  ⟨3663409,3937642⟩,
  ⟨3663359,3937596⟩,
  ⟨3663308,3937549⟩,
  ⟨3663258,3937503⟩,
  ⟨3663207,3937456⟩,
  ⟨3663156,3937410⟩,
  ⟨3663106,3937363⟩
]

theorem screenA433200Block10304_10336 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10304 screenA433200Boundary10336 screenA433200Rows10304_10336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 10304 screenA433200Rows10304_10336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows10336_10368 : List CellEndpoint := [
  ⟨3663055,3937317⟩,
  ⟨3663005,3937271⟩,
  ⟨3662954,3937224⟩,
  ⟨3662904,3937178⟩,
  ⟨3662853,3937131⟩,
  ⟨3662803,3937085⟩,
  ⟨3662752,3937038⟩,
  ⟨3662702,3936992⟩,
  ⟨3662651,3936946⟩,
  ⟨3662601,3936899⟩,
  ⟨3662551,3936853⟩,
  ⟨3662500,3936806⟩,
  ⟨3662450,3936760⟩,
  ⟨3662399,3936713⟩,
  ⟨3662349,3936667⟩,
  ⟨3662298,3936621⟩,
  ⟨3662248,3936574⟩,
  ⟨3662197,3936528⟩,
  ⟨3662147,3936482⟩,
  ⟨3662096,3936435⟩,
  ⟨3662046,3936389⟩,
  ⟨3661996,3936342⟩,
  ⟨3661945,3936296⟩,
  ⟨3661895,3936250⟩,
  ⟨3661844,3936203⟩,
  ⟨3661794,3936157⟩,
  ⟨3661743,3936111⟩,
  ⟨3661693,3936064⟩,
  ⟨3661643,3936018⟩,
  ⟨3661592,3935972⟩,
  ⟨3661542,3935925⟩,
  ⟨3661491,3935879⟩
]

theorem screenA433200Block10336_10368 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10336 screenA433200Boundary10368 screenA433200Rows10336_10368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 10336 screenA433200Rows10336_10368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows10368_10400 : List CellEndpoint := [
  ⟨3661441,3935833⟩,
  ⟨3661391,3935786⟩,
  ⟨3661340,3935740⟩,
  ⟨3661290,3935694⟩,
  ⟨3661240,3935647⟩,
  ⟨3661189,3935601⟩,
  ⟨3661139,3935555⟩,
  ⟨3661088,3935509⟩,
  ⟨3661038,3935462⟩,
  ⟨3660988,3935416⟩,
  ⟨3660937,3935370⟩,
  ⟨3660887,3935323⟩,
  ⟨3660837,3935277⟩,
  ⟨3660786,3935231⟩,
  ⟨3660736,3935185⟩,
  ⟨3660686,3935138⟩,
  ⟨3660635,3935092⟩,
  ⟨3660585,3935046⟩,
  ⟨3660535,3935000⟩,
  ⟨3660484,3934953⟩,
  ⟨3660434,3934907⟩,
  ⟨3660384,3934861⟩,
  ⟨3660333,3934815⟩,
  ⟨3660283,3934768⟩,
  ⟨3660233,3934722⟩,
  ⟨3660182,3934676⟩,
  ⟨3660132,3934630⟩,
  ⟨3660082,3934583⟩,
  ⟨3660031,3934537⟩,
  ⟨3659981,3934491⟩,
  ⟨3659931,3934445⟩,
  ⟨3659881,3934399⟩
]

theorem screenA433200Block10368_10400 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10368 screenA433200Boundary10400 screenA433200Rows10368_10400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 10368 screenA433200Rows10368_10400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows10400_10432 : List CellEndpoint := [
  ⟨3659830,3934352⟩,
  ⟨3659780,3934306⟩,
  ⟨3659730,3934260⟩,
  ⟨3659680,3934214⟩,
  ⟨3659629,3934168⟩,
  ⟨3659579,3934122⟩,
  ⟨3659529,3934075⟩,
  ⟨3659479,3934029⟩,
  ⟨3659428,3933983⟩,
  ⟨3659378,3933937⟩,
  ⟨3659328,3933891⟩,
  ⟨3659278,3933845⟩,
  ⟨3659227,3933798⟩,
  ⟨3659177,3933752⟩,
  ⟨3659127,3933706⟩,
  ⟨3659077,3933660⟩,
  ⟨3659027,3933614⟩,
  ⟨3658976,3933568⟩,
  ⟨3658926,3933522⟩,
  ⟨3658876,3933475⟩,
  ⟨3658826,3933429⟩,
  ⟨3658776,3933383⟩,
  ⟨3658725,3933337⟩,
  ⟨3658675,3933291⟩,
  ⟨3658625,3933245⟩,
  ⟨3658575,3933199⟩,
  ⟨3658525,3933153⟩,
  ⟨3658474,3933107⟩,
  ⟨3658424,3933061⟩,
  ⟨3658374,3933014⟩,
  ⟨3658324,3932968⟩,
  ⟨3658274,3932922⟩
]

theorem screenA433200Block10400_10432 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10400 screenA433200Boundary10432 screenA433200Rows10400_10432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 10400 screenA433200Rows10400_10432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows10432_10464 : List CellEndpoint := [
  ⟨3658224,3932876⟩,
  ⟨3658174,3932830⟩,
  ⟨3658123,3932784⟩,
  ⟨3658073,3932738⟩,
  ⟨3658023,3932692⟩,
  ⟨3657973,3932646⟩,
  ⟨3657923,3932600⟩,
  ⟨3657873,3932554⟩,
  ⟨3657823,3932508⟩,
  ⟨3657773,3932462⟩,
  ⟨3657722,3932416⟩,
  ⟨3657672,3932370⟩,
  ⟨3657622,3932324⟩,
  ⟨3657572,3932278⟩,
  ⟨3657522,3932232⟩,
  ⟨3657472,3932186⟩,
  ⟨3657422,3932140⟩,
  ⟨3657372,3932094⟩,
  ⟨3657322,3932048⟩,
  ⟨3657272,3932002⟩,
  ⟨3657222,3931956⟩,
  ⟨3657172,3931910⟩,
  ⟨3657121,3931864⟩,
  ⟨3657071,3931818⟩,
  ⟨3657021,3931772⟩,
  ⟨3656971,3931726⟩,
  ⟨3656921,3931680⟩,
  ⟨3656871,3931634⟩,
  ⟨3656821,3931588⟩,
  ⟨3656771,3931542⟩,
  ⟨3656721,3931496⟩,
  ⟨3656671,3931450⟩
]

theorem screenA433200Block10432_10464 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10432 screenA433200Boundary10464 screenA433200Rows10432_10464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 10432 screenA433200Rows10432_10464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows10464_10496 : List CellEndpoint := [
  ⟨3656621,3931404⟩,
  ⟨3656571,3931358⟩,
  ⟨3656521,3931312⟩,
  ⟨3656471,3931266⟩,
  ⟨3656421,3931220⟩,
  ⟨3656371,3931174⟩,
  ⟨3656321,3931129⟩,
  ⟨3656271,3931083⟩,
  ⟨3656221,3931037⟩,
  ⟨3656171,3930991⟩,
  ⟨3656121,3930945⟩,
  ⟨3656071,3930899⟩,
  ⟨3656021,3930853⟩,
  ⟨3655971,3930807⟩,
  ⟨3655921,3930761⟩,
  ⟨3655871,3930715⟩,
  ⟨3655821,3930670⟩,
  ⟨3655771,3930624⟩,
  ⟨3655721,3930578⟩,
  ⟨3655671,3930532⟩,
  ⟨3655622,3930486⟩,
  ⟨3655572,3930440⟩,
  ⟨3655522,3930394⟩,
  ⟨3655472,3930348⟩,
  ⟨3655422,3930303⟩,
  ⟨3655372,3930257⟩,
  ⟨3655322,3930211⟩,
  ⟨3655272,3930165⟩,
  ⟨3655222,3930119⟩,
  ⟨3655172,3930073⟩,
  ⟨3655122,3930028⟩,
  ⟨3655072,3929982⟩
]

theorem screenA433200Block10464_10496 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10464 screenA433200Boundary10496 screenA433200Rows10464_10496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 10464 screenA433200Rows10464_10496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows10496_10528 : List CellEndpoint := [
  ⟨3655023,3929936⟩,
  ⟨3654973,3929890⟩,
  ⟨3654923,3929844⟩,
  ⟨3654873,3929799⟩,
  ⟨3654823,3929753⟩,
  ⟨3654773,3929707⟩,
  ⟨3654723,3929661⟩,
  ⟨3654673,3929615⟩,
  ⟨3654623,3929570⟩,
  ⟨3654574,3929524⟩,
  ⟨3654524,3929478⟩,
  ⟨3654474,3929432⟩,
  ⟨3654424,3929386⟩,
  ⟨3654374,3929341⟩,
  ⟨3654324,3929295⟩,
  ⟨3654274,3929249⟩,
  ⟨3654225,3929203⟩,
  ⟨3654175,3929158⟩,
  ⟨3654125,3929112⟩,
  ⟨3654075,3929066⟩,
  ⟨3654025,3929020⟩,
  ⟨3653975,3928975⟩,
  ⟨3653926,3928929⟩,
  ⟨3653876,3928883⟩,
  ⟨3653826,3928837⟩,
  ⟨3653776,3928792⟩,
  ⟨3653726,3928746⟩,
  ⟨3653677,3928700⟩,
  ⟨3653627,3928655⟩,
  ⟨3653577,3928609⟩,
  ⟨3653527,3928563⟩,
  ⟨3653477,3928517⟩
]

theorem screenA433200Block10496_10528 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10496 screenA433200Boundary10528 screenA433200Rows10496_10528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 10496 screenA433200Rows10496_10528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows10528_10560 : List CellEndpoint := [
  ⟨3653428,3928472⟩,
  ⟨3653378,3928426⟩,
  ⟨3653328,3928380⟩,
  ⟨3653278,3928335⟩,
  ⟨3653228,3928289⟩,
  ⟨3653179,3928243⟩,
  ⟨3653129,3928198⟩,
  ⟨3653079,3928152⟩,
  ⟨3653029,3928106⟩,
  ⟨3652980,3928061⟩,
  ⟨3652930,3928015⟩,
  ⟨3652880,3927969⟩,
  ⟨3652830,3927924⟩,
  ⟨3652781,3927878⟩,
  ⟨3652731,3927832⟩,
  ⟨3652681,3927787⟩,
  ⟨3652632,3927741⟩,
  ⟨3652582,3927696⟩,
  ⟨3652532,3927650⟩,
  ⟨3652482,3927604⟩,
  ⟨3652433,3927559⟩,
  ⟨3652383,3927513⟩,
  ⟨3652333,3927467⟩,
  ⟨3652284,3927422⟩,
  ⟨3652234,3927376⟩,
  ⟨3652184,3927331⟩,
  ⟨3652135,3927285⟩,
  ⟨3652085,3927239⟩,
  ⟨3652035,3927194⟩,
  ⟨3651986,3927148⟩,
  ⟨3651936,3927103⟩,
  ⟨3651886,3927057⟩
]

theorem screenA433200Block10528_10560 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10528 screenA433200Boundary10560 screenA433200Rows10528_10560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 10528 screenA433200Rows10528_10560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows10560_10592 : List CellEndpoint := [
  ⟨3651837,3927012⟩,
  ⟨3651787,3926966⟩,
  ⟨3651737,3926920⟩,
  ⟨3651688,3926875⟩,
  ⟨3651638,3926829⟩,
  ⟨3651588,3926784⟩,
  ⟨3651539,3926738⟩,
  ⟨3651489,3926693⟩,
  ⟨3651439,3926647⟩,
  ⟨3651390,3926602⟩,
  ⟨3651340,3926556⟩,
  ⟨3651291,3926510⟩,
  ⟨3651241,3926465⟩,
  ⟨3651191,3926419⟩,
  ⟨3651142,3926374⟩,
  ⟨3651092,3926328⟩,
  ⟨3651043,3926283⟩,
  ⟨3650993,3926237⟩,
  ⟨3650943,3926192⟩,
  ⟨3650894,3926146⟩,
  ⟨3650844,3926101⟩,
  ⟨3650795,3926055⟩,
  ⟨3650745,3926010⟩,
  ⟨3650695,3925964⟩,
  ⟨3650646,3925919⟩,
  ⟨3650596,3925873⟩,
  ⟨3650547,3925828⟩,
  ⟨3650497,3925783⟩,
  ⟨3650448,3925737⟩,
  ⟨3650398,3925692⟩,
  ⟨3650349,3925646⟩,
  ⟨3650299,3925601⟩
]

theorem screenA433200Block10560_10592 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10560 screenA433200Boundary10592 screenA433200Rows10560_10592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 10560 screenA433200Rows10560_10592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows10592_10624 : List CellEndpoint := [
  ⟨3650250,3925555⟩,
  ⟨3650200,3925510⟩,
  ⟨3650150,3925464⟩,
  ⟨3650101,3925419⟩,
  ⟨3650051,3925373⟩,
  ⟨3650002,3925328⟩,
  ⟨3649952,3925283⟩,
  ⟨3649903,3925237⟩,
  ⟨3649853,3925192⟩,
  ⟨3649804,3925146⟩,
  ⟨3649754,3925101⟩,
  ⟨3649705,3925056⟩,
  ⟨3649655,3925010⟩,
  ⟨3649606,3924965⟩,
  ⟨3649556,3924919⟩,
  ⟨3649507,3924874⟩,
  ⟨3649458,3924829⟩,
  ⟨3649408,3924783⟩,
  ⟨3649359,3924738⟩,
  ⟨3649309,3924692⟩,
  ⟨3649260,3924647⟩,
  ⟨3649210,3924602⟩,
  ⟨3649161,3924556⟩,
  ⟨3649111,3924511⟩,
  ⟨3649062,3924466⟩,
  ⟨3649012,3924420⟩,
  ⟨3648963,3924375⟩,
  ⟨3648914,3924330⟩,
  ⟨3648864,3924284⟩,
  ⟨3648815,3924239⟩,
  ⟨3648765,3924194⟩,
  ⟨3648716,3924148⟩
]

theorem screenA433200Block10592_10624 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10592 screenA433200Boundary10624 screenA433200Rows10592_10624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 10592 screenA433200Rows10592_10624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows10624_10656 : List CellEndpoint := [
  ⟨3648666,3924103⟩,
  ⟨3648617,3924058⟩,
  ⟨3648568,3924012⟩,
  ⟨3648518,3923967⟩,
  ⟨3648469,3923922⟩,
  ⟨3648419,3923876⟩,
  ⟨3648370,3923831⟩,
  ⟨3648321,3923786⟩,
  ⟨3648271,3923740⟩,
  ⟨3648222,3923695⟩,
  ⟨3648172,3923650⟩,
  ⟨3648123,3923605⟩,
  ⟨3648074,3923559⟩,
  ⟨3648024,3923514⟩,
  ⟨3647975,3923469⟩,
  ⟨3647926,3923423⟩,
  ⟨3647876,3923378⟩,
  ⟨3647827,3923333⟩,
  ⟨3647778,3923288⟩,
  ⟨3647728,3923242⟩,
  ⟨3647679,3923197⟩,
  ⟨3647629,3923152⟩,
  ⟨3647580,3923107⟩,
  ⟨3647531,3923061⟩,
  ⟨3647481,3923016⟩,
  ⟨3647432,3922971⟩,
  ⟨3647383,3922926⟩,
  ⟨3647333,3922880⟩,
  ⟨3647284,3922835⟩,
  ⟨3647235,3922790⟩,
  ⟨3647185,3922745⟩,
  ⟨3647136,3922700⟩
]

theorem screenA433200Block10624_10656 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10624 screenA433200Boundary10656 screenA433200Rows10624_10656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 10624 screenA433200Rows10624_10656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows10656_10688 : List CellEndpoint := [
  ⟨3647087,3922654⟩,
  ⟨3647038,3922609⟩,
  ⟨3646988,3922564⟩,
  ⟨3646939,3922519⟩,
  ⟨3646890,3922474⟩,
  ⟨3646840,3922428⟩,
  ⟨3646791,3922383⟩,
  ⟨3646742,3922338⟩,
  ⟨3646693,3922293⟩,
  ⟨3646643,3922248⟩,
  ⟨3646594,3922203⟩,
  ⟨3646545,3922157⟩,
  ⟨3646496,3922112⟩,
  ⟨3646446,3922067⟩,
  ⟨3646397,3922022⟩,
  ⟨3646348,3921977⟩,
  ⟨3646299,3921932⟩,
  ⟨3646249,3921886⟩,
  ⟨3646200,3921841⟩,
  ⟨3646151,3921796⟩,
  ⟨3646102,3921751⟩,
  ⟨3646052,3921706⟩,
  ⟨3646003,3921661⟩,
  ⟨3645954,3921616⟩,
  ⟨3645905,3921571⟩,
  ⟨3645855,3921525⟩,
  ⟨3645806,3921480⟩,
  ⟨3645757,3921435⟩,
  ⟨3645708,3921390⟩,
  ⟨3645659,3921345⟩,
  ⟨3645609,3921300⟩,
  ⟨3645560,3921255⟩
]

theorem screenA433200Block10656_10688 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10656 screenA433200Boundary10688 screenA433200Rows10656_10688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 10656 screenA433200Rows10656_10688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows10688_10720 : List CellEndpoint := [
  ⟨3645511,3921210⟩,
  ⟨3645462,3921165⟩,
  ⟨3645413,3921120⟩,
  ⟨3645364,3921075⟩,
  ⟨3645314,3921029⟩,
  ⟨3645265,3920984⟩,
  ⟨3645216,3920939⟩,
  ⟨3645167,3920894⟩,
  ⟨3645118,3920849⟩,
  ⟨3645069,3920804⟩,
  ⟨3645019,3920759⟩,
  ⟨3644970,3920714⟩,
  ⟨3644921,3920669⟩,
  ⟨3644872,3920624⟩,
  ⟨3644823,3920579⟩,
  ⟨3644774,3920534⟩,
  ⟨3644725,3920489⟩,
  ⟨3644676,3920444⟩,
  ⟨3644626,3920399⟩,
  ⟨3644577,3920354⟩,
  ⟨3644528,3920309⟩,
  ⟨3644479,3920264⟩,
  ⟨3644430,3920219⟩,
  ⟨3644381,3920174⟩,
  ⟨3644332,3920129⟩,
  ⟨3644283,3920084⟩,
  ⟨3644234,3920039⟩,
  ⟨3644185,3919994⟩,
  ⟨3644136,3919949⟩,
  ⟨3644086,3919904⟩,
  ⟨3644037,3919859⟩,
  ⟨3643988,3919814⟩
]

theorem screenA433200Block10688_10720 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10688 screenA433200Boundary10720 screenA433200Rows10688_10720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 10688 screenA433200Rows10688_10720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows10720_10752 : List CellEndpoint := [
  ⟨3643939,3919769⟩,
  ⟨3643890,3919724⟩,
  ⟨3643841,3919679⟩,
  ⟨3643792,3919634⟩,
  ⟨3643743,3919589⟩,
  ⟨3643694,3919544⟩,
  ⟨3643645,3919499⟩,
  ⟨3643596,3919454⟩,
  ⟨3643547,3919409⟩,
  ⟨3643498,3919364⟩,
  ⟨3643449,3919319⟩,
  ⟨3643400,3919275⟩,
  ⟨3643351,3919230⟩,
  ⟨3643302,3919185⟩,
  ⟨3643253,3919140⟩,
  ⟨3643204,3919095⟩,
  ⟨3643155,3919050⟩,
  ⟨3643106,3919005⟩,
  ⟨3643057,3918960⟩,
  ⟨3643008,3918915⟩,
  ⟨3642959,3918870⟩,
  ⟨3642910,3918826⟩,
  ⟨3642861,3918781⟩,
  ⟨3642812,3918736⟩,
  ⟨3642763,3918691⟩,
  ⟨3642714,3918646⟩,
  ⟨3642665,3918601⟩,
  ⟨3642616,3918556⟩,
  ⟨3642567,3918511⟩,
  ⟨3642518,3918467⟩,
  ⟨3642469,3918422⟩,
  ⟨3642420,3918377⟩
]

theorem screenA433200Block10720_10752 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10720 screenA433200Boundary10752 screenA433200Rows10720_10752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 10720 screenA433200Rows10720_10752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows10240_10304 : List CellEndpoint := screenA433200Rows10240_10272++screenA433200Rows10272_10304
theorem screenA433200Block10240_10304 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10240 screenA433200Boundary10304 screenA433200Rows10240_10304 :=
  screenA433200Block10240_10272.append screenA433200Block10272_10304

def screenA433200Rows10304_10368 : List CellEndpoint := screenA433200Rows10304_10336++screenA433200Rows10336_10368
theorem screenA433200Block10304_10368 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10304 screenA433200Boundary10368 screenA433200Rows10304_10368 :=
  screenA433200Block10304_10336.append screenA433200Block10336_10368

def screenA433200Rows10240_10368 : List CellEndpoint := screenA433200Rows10240_10304++screenA433200Rows10304_10368
theorem screenA433200Block10240_10368 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10240 screenA433200Boundary10368 screenA433200Rows10240_10368 :=
  screenA433200Block10240_10304.append screenA433200Block10304_10368

def screenA433200Rows10368_10432 : List CellEndpoint := screenA433200Rows10368_10400++screenA433200Rows10400_10432
theorem screenA433200Block10368_10432 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10368 screenA433200Boundary10432 screenA433200Rows10368_10432 :=
  screenA433200Block10368_10400.append screenA433200Block10400_10432

def screenA433200Rows10432_10496 : List CellEndpoint := screenA433200Rows10432_10464++screenA433200Rows10464_10496
theorem screenA433200Block10432_10496 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10432 screenA433200Boundary10496 screenA433200Rows10432_10496 :=
  screenA433200Block10432_10464.append screenA433200Block10464_10496

def screenA433200Rows10368_10496 : List CellEndpoint := screenA433200Rows10368_10432++screenA433200Rows10432_10496
theorem screenA433200Block10368_10496 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10368 screenA433200Boundary10496 screenA433200Rows10368_10496 :=
  screenA433200Block10368_10432.append screenA433200Block10432_10496

def screenA433200Rows10240_10496 : List CellEndpoint := screenA433200Rows10240_10368++screenA433200Rows10368_10496
theorem screenA433200Block10240_10496 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10240 screenA433200Boundary10496 screenA433200Rows10240_10496 :=
  screenA433200Block10240_10368.append screenA433200Block10368_10496

def screenA433200Rows10496_10560 : List CellEndpoint := screenA433200Rows10496_10528++screenA433200Rows10528_10560
theorem screenA433200Block10496_10560 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10496 screenA433200Boundary10560 screenA433200Rows10496_10560 :=
  screenA433200Block10496_10528.append screenA433200Block10528_10560

def screenA433200Rows10560_10624 : List CellEndpoint := screenA433200Rows10560_10592++screenA433200Rows10592_10624
theorem screenA433200Block10560_10624 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10560 screenA433200Boundary10624 screenA433200Rows10560_10624 :=
  screenA433200Block10560_10592.append screenA433200Block10592_10624

def screenA433200Rows10496_10624 : List CellEndpoint := screenA433200Rows10496_10560++screenA433200Rows10560_10624
theorem screenA433200Block10496_10624 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10496 screenA433200Boundary10624 screenA433200Rows10496_10624 :=
  screenA433200Block10496_10560.append screenA433200Block10560_10624

def screenA433200Rows10624_10688 : List CellEndpoint := screenA433200Rows10624_10656++screenA433200Rows10656_10688
theorem screenA433200Block10624_10688 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10624 screenA433200Boundary10688 screenA433200Rows10624_10688 :=
  screenA433200Block10624_10656.append screenA433200Block10656_10688

def screenA433200Rows10688_10752 : List CellEndpoint := screenA433200Rows10688_10720++screenA433200Rows10720_10752
theorem screenA433200Block10688_10752 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10688 screenA433200Boundary10752 screenA433200Rows10688_10752 :=
  screenA433200Block10688_10720.append screenA433200Block10720_10752

def screenA433200Rows10624_10752 : List CellEndpoint := screenA433200Rows10624_10688++screenA433200Rows10688_10752
theorem screenA433200Block10624_10752 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10624 screenA433200Boundary10752 screenA433200Rows10624_10752 :=
  screenA433200Block10624_10688.append screenA433200Block10688_10752

def screenA433200Rows10496_10752 : List CellEndpoint := screenA433200Rows10496_10624++screenA433200Rows10624_10752
theorem screenA433200Block10496_10752 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10496 screenA433200Boundary10752 screenA433200Rows10496_10752 :=
  screenA433200Block10496_10624.append screenA433200Block10624_10752

def screenA433200Rows10240_10752 : List CellEndpoint := screenA433200Rows10240_10496++screenA433200Rows10496_10752
theorem screenA433200Block10240_10752 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10240 screenA433200Boundary10752 screenA433200Rows10240_10752 :=
  screenA433200Block10240_10496.append screenA433200Block10496_10752

end V8.RealModel.ScreenGrid
