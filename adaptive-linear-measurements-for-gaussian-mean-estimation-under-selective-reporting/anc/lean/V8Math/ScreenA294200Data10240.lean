import V8Math.ScreenA294200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA294200Rows10240_10272 : List CellEndpoint := [
  ⟨3559638,3839930⟩,
  ⟨3559586,3839882⟩,
  ⟨3559534,3839834⟩,
  ⟨3559482,3839786⟩,
  ⟨3559430,3839738⟩,
  ⟨3559378,3839690⟩,
  ⟨3559326,3839642⟩,
  ⟨3559274,3839594⟩,
  ⟨3559222,3839546⟩,
  ⟨3559170,3839498⟩,
  ⟨3559118,3839450⟩,
  ⟨3559066,3839403⟩,
  ⟨3559014,3839355⟩,
  ⟨3558962,3839307⟩,
  ⟨3558910,3839259⟩,
  ⟨3558858,3839211⟩,
  ⟨3558806,3839163⟩,
  ⟨3558754,3839115⟩,
  ⟨3558702,3839067⟩,
  ⟨3558650,3839019⟩,
  ⟨3558598,3838972⟩,
  ⟨3558546,3838924⟩,
  ⟨3558494,3838876⟩,
  ⟨3558442,3838828⟩,
  ⟨3558390,3838780⟩,
  ⟨3558338,3838732⟩,
  ⟨3558287,3838684⟩,
  ⟨3558235,3838637⟩,
  ⟨3558183,3838589⟩,
  ⟨3558131,3838541⟩,
  ⟨3558079,3838493⟩,
  ⟨3558027,3838445⟩
]

theorem screenA294200Block10240_10272 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10240 screenA294200Boundary10272 screenA294200Rows10240_10272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 10240 screenA294200Rows10240_10272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows10272_10304 : List CellEndpoint := [
  ⟨3557975,3838397⟩,
  ⟨3557923,3838350⟩,
  ⟨3557871,3838302⟩,
  ⟨3557819,3838254⟩,
  ⟨3557767,3838206⟩,
  ⟨3557716,3838158⟩,
  ⟨3557664,3838111⟩,
  ⟨3557612,3838063⟩,
  ⟨3557560,3838015⟩,
  ⟨3557508,3837967⟩,
  ⟨3557456,3837920⟩,
  ⟨3557404,3837872⟩,
  ⟨3557352,3837824⟩,
  ⟨3557301,3837776⟩,
  ⟨3557249,3837728⟩,
  ⟨3557197,3837681⟩,
  ⟨3557145,3837633⟩,
  ⟨3557093,3837585⟩,
  ⟨3557041,3837537⟩,
  ⟨3556990,3837490⟩,
  ⟨3556938,3837442⟩,
  ⟨3556886,3837394⟩,
  ⟨3556834,3837346⟩,
  ⟨3556782,3837299⟩,
  ⟨3556731,3837251⟩,
  ⟨3556679,3837203⟩,
  ⟨3556627,3837156⟩,
  ⟨3556575,3837108⟩,
  ⟨3556523,3837060⟩,
  ⟨3556472,3837013⟩,
  ⟨3556420,3836965⟩,
  ⟨3556368,3836917⟩
]

theorem screenA294200Block10272_10304 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10272 screenA294200Boundary10304 screenA294200Rows10272_10304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 10272 screenA294200Rows10272_10304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows10304_10336 : List CellEndpoint := [
  ⟨3556316,3836869⟩,
  ⟨3556265,3836822⟩,
  ⟨3556213,3836774⟩,
  ⟨3556161,3836726⟩,
  ⟨3556109,3836679⟩,
  ⟨3556058,3836631⟩,
  ⟨3556006,3836583⟩,
  ⟨3555954,3836536⟩,
  ⟨3555902,3836488⟩,
  ⟨3555851,3836440⟩,
  ⟨3555799,3836393⟩,
  ⟨3555747,3836345⟩,
  ⟨3555695,3836297⟩,
  ⟨3555644,3836250⟩,
  ⟨3555592,3836202⟩,
  ⟨3555540,3836155⟩,
  ⟨3555489,3836107⟩,
  ⟨3555437,3836059⟩,
  ⟨3555385,3836012⟩,
  ⟨3555333,3835964⟩,
  ⟨3555282,3835917⟩,
  ⟨3555230,3835869⟩,
  ⟨3555178,3835821⟩,
  ⟨3555127,3835774⟩,
  ⟨3555075,3835726⟩,
  ⟨3555023,3835679⟩,
  ⟨3554972,3835631⟩,
  ⟨3554920,3835583⟩,
  ⟨3554868,3835536⟩,
  ⟨3554817,3835488⟩,
  ⟨3554765,3835441⟩,
  ⟨3554713,3835393⟩
]

theorem screenA294200Block10304_10336 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10304 screenA294200Boundary10336 screenA294200Rows10304_10336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 10304 screenA294200Rows10304_10336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows10336_10368 : List CellEndpoint := [
  ⟨3554662,3835346⟩,
  ⟨3554610,3835298⟩,
  ⟨3554559,3835250⟩,
  ⟨3554507,3835203⟩,
  ⟨3554455,3835155⟩,
  ⟨3554404,3835108⟩,
  ⟨3554352,3835060⟩,
  ⟨3554300,3835013⟩,
  ⟨3554249,3834965⟩,
  ⟨3554197,3834918⟩,
  ⟨3554146,3834870⟩,
  ⟨3554094,3834823⟩,
  ⟨3554042,3834775⟩,
  ⟨3553991,3834728⟩,
  ⟨3553939,3834680⟩,
  ⟨3553888,3834633⟩,
  ⟨3553836,3834585⟩,
  ⟨3553784,3834538⟩,
  ⟨3553733,3834490⟩,
  ⟨3553681,3834443⟩,
  ⟨3553630,3834395⟩,
  ⟨3553578,3834348⟩,
  ⟨3553527,3834300⟩,
  ⟨3553475,3834253⟩,
  ⟨3553423,3834205⟩,
  ⟨3553372,3834158⟩,
  ⟨3553320,3834110⟩,
  ⟨3553269,3834063⟩,
  ⟨3553217,3834016⟩,
  ⟨3553166,3833968⟩,
  ⟨3553114,3833921⟩,
  ⟨3553063,3833873⟩
]

theorem screenA294200Block10336_10368 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10336 screenA294200Boundary10368 screenA294200Rows10336_10368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 10336 screenA294200Rows10336_10368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows10368_10400 : List CellEndpoint := [
  ⟨3553011,3833826⟩,
  ⟨3552960,3833778⟩,
  ⟨3552908,3833731⟩,
  ⟨3552857,3833684⟩,
  ⟨3552805,3833636⟩,
  ⟨3552754,3833589⟩,
  ⟨3552702,3833541⟩,
  ⟨3552651,3833494⟩,
  ⟨3552599,3833447⟩,
  ⟨3552548,3833399⟩,
  ⟨3552496,3833352⟩,
  ⟨3552445,3833304⟩,
  ⟨3552393,3833257⟩,
  ⟨3552342,3833210⟩,
  ⟨3552290,3833162⟩,
  ⟨3552239,3833115⟩,
  ⟨3552187,3833068⟩,
  ⟨3552136,3833020⟩,
  ⟨3552084,3832973⟩,
  ⟨3552033,3832926⟩,
  ⟨3551982,3832878⟩,
  ⟨3551930,3832831⟩,
  ⟨3551879,3832783⟩,
  ⟨3551827,3832736⟩,
  ⟨3551776,3832689⟩,
  ⟨3551724,3832641⟩,
  ⟨3551673,3832594⟩,
  ⟨3551622,3832547⟩,
  ⟨3551570,3832500⟩,
  ⟨3551519,3832452⟩,
  ⟨3551467,3832405⟩,
  ⟨3551416,3832358⟩
]

theorem screenA294200Block10368_10400 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10368 screenA294200Boundary10400 screenA294200Rows10368_10400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 10368 screenA294200Rows10368_10400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows10400_10432 : List CellEndpoint := [
  ⟨3551365,3832310⟩,
  ⟨3551313,3832263⟩,
  ⟨3551262,3832216⟩,
  ⟨3551210,3832168⟩,
  ⟨3551159,3832121⟩,
  ⟨3551108,3832074⟩,
  ⟨3551056,3832027⟩,
  ⟨3551005,3831979⟩,
  ⟨3550954,3831932⟩,
  ⟨3550902,3831885⟩,
  ⟨3550851,3831838⟩,
  ⟨3550800,3831790⟩,
  ⟨3550748,3831743⟩,
  ⟨3550697,3831696⟩,
  ⟨3550646,3831649⟩,
  ⟨3550594,3831601⟩,
  ⟨3550543,3831554⟩,
  ⟨3550492,3831507⟩,
  ⟨3550440,3831460⟩,
  ⟨3550389,3831412⟩,
  ⟨3550338,3831365⟩,
  ⟨3550286,3831318⟩,
  ⟨3550235,3831271⟩,
  ⟨3550184,3831224⟩,
  ⟨3550133,3831176⟩,
  ⟨3550081,3831129⟩,
  ⟨3550030,3831082⟩,
  ⟨3549979,3831035⟩,
  ⟨3549927,3830988⟩,
  ⟨3549876,3830940⟩,
  ⟨3549825,3830893⟩,
  ⟨3549774,3830846⟩
]

theorem screenA294200Block10400_10432 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10400 screenA294200Boundary10432 screenA294200Rows10400_10432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 10400 screenA294200Rows10400_10432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows10432_10464 : List CellEndpoint := [
  ⟨3549722,3830799⟩,
  ⟨3549671,3830752⟩,
  ⟨3549620,3830705⟩,
  ⟨3549569,3830657⟩,
  ⟨3549517,3830610⟩,
  ⟨3549466,3830563⟩,
  ⟨3549415,3830516⟩,
  ⟨3549364,3830469⟩,
  ⟨3549313,3830422⟩,
  ⟨3549261,3830375⟩,
  ⟨3549210,3830327⟩,
  ⟨3549159,3830280⟩,
  ⟨3549108,3830233⟩,
  ⟨3549056,3830186⟩,
  ⟨3549005,3830139⟩,
  ⟨3548954,3830092⟩,
  ⟨3548903,3830045⟩,
  ⟨3548852,3829998⟩,
  ⟨3548800,3829950⟩,
  ⟨3548749,3829903⟩,
  ⟨3548698,3829856⟩,
  ⟨3548647,3829809⟩,
  ⟨3548596,3829762⟩,
  ⟨3548545,3829715⟩,
  ⟨3548493,3829668⟩,
  ⟨3548442,3829621⟩,
  ⟨3548391,3829574⟩,
  ⟨3548340,3829527⟩,
  ⟨3548289,3829480⟩,
  ⟨3548238,3829433⟩,
  ⟨3548187,3829386⟩,
  ⟨3548135,3829339⟩
]

theorem screenA294200Block10432_10464 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10432 screenA294200Boundary10464 screenA294200Rows10432_10464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 10432 screenA294200Rows10432_10464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows10464_10496 : List CellEndpoint := [
  ⟨3548084,3829292⟩,
  ⟨3548033,3829245⟩,
  ⟨3547982,3829197⟩,
  ⟨3547931,3829150⟩,
  ⟨3547880,3829103⟩,
  ⟨3547829,3829056⟩,
  ⟨3547777,3829009⟩,
  ⟨3547726,3828962⟩,
  ⟨3547675,3828915⟩,
  ⟨3547624,3828868⟩,
  ⟨3547573,3828821⟩,
  ⟨3547522,3828774⟩,
  ⟨3547471,3828727⟩,
  ⟨3547420,3828680⟩,
  ⟨3547369,3828633⟩,
  ⟨3547318,3828586⟩,
  ⟨3547267,3828539⟩,
  ⟨3547215,3828492⟩,
  ⟨3547164,3828445⟩,
  ⟨3547113,3828398⟩,
  ⟨3547062,3828352⟩,
  ⟨3547011,3828305⟩,
  ⟨3546960,3828258⟩,
  ⟨3546909,3828211⟩,
  ⟨3546858,3828164⟩,
  ⟨3546807,3828117⟩,
  ⟨3546756,3828070⟩,
  ⟨3546705,3828023⟩,
  ⟨3546654,3827976⟩,
  ⟨3546603,3827929⟩,
  ⟨3546552,3827882⟩,
  ⟨3546501,3827835⟩
]

theorem screenA294200Block10464_10496 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10464 screenA294200Boundary10496 screenA294200Rows10464_10496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 10464 screenA294200Rows10464_10496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows10496_10528 : List CellEndpoint := [
  ⟨3546450,3827788⟩,
  ⟨3546399,3827741⟩,
  ⟨3546348,3827694⟩,
  ⟨3546297,3827648⟩,
  ⟨3546246,3827601⟩,
  ⟨3546195,3827554⟩,
  ⟨3546144,3827507⟩,
  ⟨3546093,3827460⟩,
  ⟨3546042,3827413⟩,
  ⟨3545991,3827366⟩,
  ⟨3545940,3827319⟩,
  ⟨3545889,3827272⟩,
  ⟨3545838,3827226⟩,
  ⟨3545787,3827179⟩,
  ⟨3545736,3827132⟩,
  ⟨3545685,3827085⟩,
  ⟨3545634,3827038⟩,
  ⟨3545583,3826991⟩,
  ⟨3545532,3826944⟩,
  ⟨3545481,3826898⟩,
  ⟨3545431,3826851⟩,
  ⟨3545380,3826804⟩,
  ⟨3545329,3826757⟩,
  ⟨3545278,3826710⟩,
  ⟨3545227,3826663⟩,
  ⟨3545176,3826617⟩,
  ⟨3545125,3826570⟩,
  ⟨3545074,3826523⟩,
  ⟨3545023,3826476⟩,
  ⟨3544972,3826429⟩,
  ⟨3544921,3826383⟩,
  ⟨3544871,3826336⟩
]

theorem screenA294200Block10496_10528 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10496 screenA294200Boundary10528 screenA294200Rows10496_10528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 10496 screenA294200Rows10496_10528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows10528_10560 : List CellEndpoint := [
  ⟨3544820,3826289⟩,
  ⟨3544769,3826242⟩,
  ⟨3544718,3826196⟩,
  ⟨3544667,3826149⟩,
  ⟨3544616,3826102⟩,
  ⟨3544565,3826055⟩,
  ⟨3544514,3826008⟩,
  ⟨3544464,3825962⟩,
  ⟨3544413,3825915⟩,
  ⟨3544362,3825868⟩,
  ⟨3544311,3825821⟩,
  ⟨3544260,3825775⟩,
  ⟨3544209,3825728⟩,
  ⟨3544159,3825681⟩,
  ⟨3544108,3825634⟩,
  ⟨3544057,3825588⟩,
  ⟨3544006,3825541⟩,
  ⟨3543955,3825494⟩,
  ⟨3543904,3825448⟩,
  ⟨3543854,3825401⟩,
  ⟨3543803,3825354⟩,
  ⟨3543752,3825307⟩,
  ⟨3543701,3825261⟩,
  ⟨3543650,3825214⟩,
  ⟨3543600,3825167⟩,
  ⟨3543549,3825121⟩,
  ⟨3543498,3825074⟩,
  ⟨3543447,3825027⟩,
  ⟨3543397,3824981⟩,
  ⟨3543346,3824934⟩,
  ⟨3543295,3824887⟩,
  ⟨3543244,3824841⟩
]

theorem screenA294200Block10528_10560 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10528 screenA294200Boundary10560 screenA294200Rows10528_10560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 10528 screenA294200Rows10528_10560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows10560_10592 : List CellEndpoint := [
  ⟨3543193,3824794⟩,
  ⟨3543143,3824747⟩,
  ⟨3543092,3824701⟩,
  ⟨3543041,3824654⟩,
  ⟨3542990,3824607⟩,
  ⟨3542940,3824561⟩,
  ⟨3542889,3824514⟩,
  ⟨3542838,3824467⟩,
  ⟨3542788,3824421⟩,
  ⟨3542737,3824374⟩,
  ⟨3542686,3824327⟩,
  ⟨3542635,3824281⟩,
  ⟨3542585,3824234⟩,
  ⟨3542534,3824188⟩,
  ⟨3542483,3824141⟩,
  ⟨3542433,3824094⟩,
  ⟨3542382,3824048⟩,
  ⟨3542331,3824001⟩,
  ⟨3542280,3823955⟩,
  ⟨3542230,3823908⟩,
  ⟨3542179,3823861⟩,
  ⟨3542128,3823815⟩,
  ⟨3542078,3823768⟩,
  ⟨3542027,3823722⟩,
  ⟨3541976,3823675⟩,
  ⟨3541926,3823629⟩,
  ⟨3541875,3823582⟩,
  ⟨3541824,3823535⟩,
  ⟨3541774,3823489⟩,
  ⟨3541723,3823442⟩,
  ⟨3541672,3823396⟩,
  ⟨3541622,3823349⟩
]

theorem screenA294200Block10560_10592 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10560 screenA294200Boundary10592 screenA294200Rows10560_10592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 10560 screenA294200Rows10560_10592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows10592_10624 : List CellEndpoint := [
  ⟨3541571,3823303⟩,
  ⟨3541520,3823256⟩,
  ⟨3541470,3823210⟩,
  ⟨3541419,3823163⟩,
  ⟨3541369,3823117⟩,
  ⟨3541318,3823070⟩,
  ⟨3541267,3823024⟩,
  ⟨3541217,3822977⟩,
  ⟨3541166,3822931⟩,
  ⟨3541116,3822884⟩,
  ⟨3541065,3822838⟩,
  ⟨3541014,3822791⟩,
  ⟨3540964,3822745⟩,
  ⟨3540913,3822698⟩,
  ⟨3540863,3822652⟩,
  ⟨3540812,3822605⟩,
  ⟨3540761,3822559⟩,
  ⟨3540711,3822512⟩,
  ⟨3540660,3822466⟩,
  ⟨3540610,3822419⟩,
  ⟨3540559,3822373⟩,
  ⟨3540509,3822326⟩,
  ⟨3540458,3822280⟩,
  ⟨3540408,3822233⟩,
  ⟨3540357,3822187⟩,
  ⟨3540306,3822140⟩,
  ⟨3540256,3822094⟩,
  ⟨3540205,3822048⟩,
  ⟨3540155,3822001⟩,
  ⟨3540104,3821955⟩,
  ⟨3540054,3821908⟩,
  ⟨3540003,3821862⟩
]

theorem screenA294200Block10592_10624 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10592 screenA294200Boundary10624 screenA294200Rows10592_10624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 10592 screenA294200Rows10592_10624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows10624_10656 : List CellEndpoint := [
  ⟨3539953,3821815⟩,
  ⟨3539902,3821769⟩,
  ⟨3539852,3821723⟩,
  ⟨3539801,3821676⟩,
  ⟨3539751,3821630⟩,
  ⟨3539700,3821583⟩,
  ⟨3539650,3821537⟩,
  ⟨3539599,3821491⟩,
  ⟨3539549,3821444⟩,
  ⟨3539498,3821398⟩,
  ⟨3539448,3821352⟩,
  ⟨3539397,3821305⟩,
  ⟨3539347,3821259⟩,
  ⟨3539297,3821212⟩,
  ⟨3539246,3821166⟩,
  ⟨3539196,3821120⟩,
  ⟨3539145,3821073⟩,
  ⟨3539095,3821027⟩,
  ⟨3539044,3820981⟩,
  ⟨3538994,3820934⟩,
  ⟨3538943,3820888⟩,
  ⟨3538893,3820842⟩,
  ⟨3538843,3820795⟩,
  ⟨3538792,3820749⟩,
  ⟨3538742,3820703⟩,
  ⟨3538691,3820656⟩,
  ⟨3538641,3820610⟩,
  ⟨3538590,3820564⟩,
  ⟨3538540,3820517⟩,
  ⟨3538490,3820471⟩,
  ⟨3538439,3820425⟩,
  ⟨3538389,3820379⟩
]

theorem screenA294200Block10624_10656 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10624 screenA294200Boundary10656 screenA294200Rows10624_10656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 10624 screenA294200Rows10624_10656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows10656_10688 : List CellEndpoint := [
  ⟨3538338,3820332⟩,
  ⟨3538288,3820286⟩,
  ⟨3538238,3820240⟩,
  ⟨3538187,3820193⟩,
  ⟨3538137,3820147⟩,
  ⟨3538087,3820101⟩,
  ⟨3538036,3820055⟩,
  ⟨3537986,3820008⟩,
  ⟨3537935,3819962⟩,
  ⟨3537885,3819916⟩,
  ⟨3537835,3819870⟩,
  ⟨3537784,3819823⟩,
  ⟨3537734,3819777⟩,
  ⟨3537684,3819731⟩,
  ⟨3537633,3819685⟩,
  ⟨3537583,3819638⟩,
  ⟨3537533,3819592⟩,
  ⟨3537482,3819546⟩,
  ⟨3537432,3819500⟩,
  ⟨3537382,3819453⟩,
  ⟨3537331,3819407⟩,
  ⟨3537281,3819361⟩,
  ⟨3537231,3819315⟩,
  ⟨3537180,3819269⟩,
  ⟨3537130,3819222⟩,
  ⟨3537080,3819176⟩,
  ⟨3537030,3819130⟩,
  ⟨3536979,3819084⟩,
  ⟨3536929,3819038⟩,
  ⟨3536879,3818991⟩,
  ⟨3536828,3818945⟩,
  ⟨3536778,3818899⟩
]

theorem screenA294200Block10656_10688 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10656 screenA294200Boundary10688 screenA294200Rows10656_10688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 10656 screenA294200Rows10656_10688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows10688_10720 : List CellEndpoint := [
  ⟨3536728,3818853⟩,
  ⟨3536678,3818807⟩,
  ⟨3536627,3818761⟩,
  ⟨3536577,3818714⟩,
  ⟨3536527,3818668⟩,
  ⟨3536477,3818622⟩,
  ⟨3536426,3818576⟩,
  ⟨3536376,3818530⟩,
  ⟨3536326,3818484⟩,
  ⟨3536276,3818438⟩,
  ⟨3536225,3818391⟩,
  ⟨3536175,3818345⟩,
  ⟨3536125,3818299⟩,
  ⟨3536075,3818253⟩,
  ⟨3536024,3818207⟩,
  ⟨3535974,3818161⟩,
  ⟨3535924,3818115⟩,
  ⟨3535874,3818069⟩,
  ⟨3535824,3818023⟩,
  ⟨3535773,3817976⟩,
  ⟨3535723,3817930⟩,
  ⟨3535673,3817884⟩,
  ⟨3535623,3817838⟩,
  ⟨3535573,3817792⟩,
  ⟨3535522,3817746⟩,
  ⟨3535472,3817700⟩,
  ⟨3535422,3817654⟩,
  ⟨3535372,3817608⟩,
  ⟨3535322,3817562⟩,
  ⟨3535272,3817516⟩,
  ⟨3535221,3817470⟩,
  ⟨3535171,3817424⟩
]

theorem screenA294200Block10688_10720 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10688 screenA294200Boundary10720 screenA294200Rows10688_10720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 10688 screenA294200Rows10688_10720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows10720_10752 : List CellEndpoint := [
  ⟨3535121,3817378⟩,
  ⟨3535071,3817332⟩,
  ⟨3535021,3817285⟩,
  ⟨3534971,3817239⟩,
  ⟨3534920,3817193⟩,
  ⟨3534870,3817147⟩,
  ⟨3534820,3817101⟩,
  ⟨3534770,3817055⟩,
  ⟨3534720,3817009⟩,
  ⟨3534670,3816963⟩,
  ⟨3534620,3816917⟩,
  ⟨3534570,3816871⟩,
  ⟨3534520,3816825⟩,
  ⟨3534469,3816779⟩,
  ⟨3534419,3816733⟩,
  ⟨3534369,3816687⟩,
  ⟨3534319,3816641⟩,
  ⟨3534269,3816595⟩,
  ⟨3534219,3816549⟩,
  ⟨3534169,3816503⟩,
  ⟨3534119,3816457⟩,
  ⟨3534069,3816411⟩,
  ⟨3534019,3816365⟩,
  ⟨3533969,3816320⟩,
  ⟨3533919,3816274⟩,
  ⟨3533869,3816228⟩,
  ⟨3533818,3816182⟩,
  ⟨3533768,3816136⟩,
  ⟨3533718,3816090⟩,
  ⟨3533668,3816044⟩,
  ⟨3533618,3815998⟩,
  ⟨3533568,3815952⟩
]

theorem screenA294200Block10720_10752 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10720 screenA294200Boundary10752 screenA294200Rows10720_10752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 10720 screenA294200Rows10720_10752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows10240_10304 : List CellEndpoint := screenA294200Rows10240_10272++screenA294200Rows10272_10304
theorem screenA294200Block10240_10304 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10240 screenA294200Boundary10304 screenA294200Rows10240_10304 :=
  screenA294200Block10240_10272.append screenA294200Block10272_10304

def screenA294200Rows10304_10368 : List CellEndpoint := screenA294200Rows10304_10336++screenA294200Rows10336_10368
theorem screenA294200Block10304_10368 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10304 screenA294200Boundary10368 screenA294200Rows10304_10368 :=
  screenA294200Block10304_10336.append screenA294200Block10336_10368

def screenA294200Rows10240_10368 : List CellEndpoint := screenA294200Rows10240_10304++screenA294200Rows10304_10368
theorem screenA294200Block10240_10368 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10240 screenA294200Boundary10368 screenA294200Rows10240_10368 :=
  screenA294200Block10240_10304.append screenA294200Block10304_10368

def screenA294200Rows10368_10432 : List CellEndpoint := screenA294200Rows10368_10400++screenA294200Rows10400_10432
theorem screenA294200Block10368_10432 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10368 screenA294200Boundary10432 screenA294200Rows10368_10432 :=
  screenA294200Block10368_10400.append screenA294200Block10400_10432

def screenA294200Rows10432_10496 : List CellEndpoint := screenA294200Rows10432_10464++screenA294200Rows10464_10496
theorem screenA294200Block10432_10496 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10432 screenA294200Boundary10496 screenA294200Rows10432_10496 :=
  screenA294200Block10432_10464.append screenA294200Block10464_10496

def screenA294200Rows10368_10496 : List CellEndpoint := screenA294200Rows10368_10432++screenA294200Rows10432_10496
theorem screenA294200Block10368_10496 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10368 screenA294200Boundary10496 screenA294200Rows10368_10496 :=
  screenA294200Block10368_10432.append screenA294200Block10432_10496

def screenA294200Rows10240_10496 : List CellEndpoint := screenA294200Rows10240_10368++screenA294200Rows10368_10496
theorem screenA294200Block10240_10496 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10240 screenA294200Boundary10496 screenA294200Rows10240_10496 :=
  screenA294200Block10240_10368.append screenA294200Block10368_10496

def screenA294200Rows10496_10560 : List CellEndpoint := screenA294200Rows10496_10528++screenA294200Rows10528_10560
theorem screenA294200Block10496_10560 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10496 screenA294200Boundary10560 screenA294200Rows10496_10560 :=
  screenA294200Block10496_10528.append screenA294200Block10528_10560

def screenA294200Rows10560_10624 : List CellEndpoint := screenA294200Rows10560_10592++screenA294200Rows10592_10624
theorem screenA294200Block10560_10624 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10560 screenA294200Boundary10624 screenA294200Rows10560_10624 :=
  screenA294200Block10560_10592.append screenA294200Block10592_10624

def screenA294200Rows10496_10624 : List CellEndpoint := screenA294200Rows10496_10560++screenA294200Rows10560_10624
theorem screenA294200Block10496_10624 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10496 screenA294200Boundary10624 screenA294200Rows10496_10624 :=
  screenA294200Block10496_10560.append screenA294200Block10560_10624

def screenA294200Rows10624_10688 : List CellEndpoint := screenA294200Rows10624_10656++screenA294200Rows10656_10688
theorem screenA294200Block10624_10688 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10624 screenA294200Boundary10688 screenA294200Rows10624_10688 :=
  screenA294200Block10624_10656.append screenA294200Block10656_10688

def screenA294200Rows10688_10752 : List CellEndpoint := screenA294200Rows10688_10720++screenA294200Rows10720_10752
theorem screenA294200Block10688_10752 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10688 screenA294200Boundary10752 screenA294200Rows10688_10752 :=
  screenA294200Block10688_10720.append screenA294200Block10720_10752

def screenA294200Rows10624_10752 : List CellEndpoint := screenA294200Rows10624_10688++screenA294200Rows10688_10752
theorem screenA294200Block10624_10752 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10624 screenA294200Boundary10752 screenA294200Rows10624_10752 :=
  screenA294200Block10624_10688.append screenA294200Block10688_10752

def screenA294200Rows10496_10752 : List CellEndpoint := screenA294200Rows10496_10624++screenA294200Rows10624_10752
theorem screenA294200Block10496_10752 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10496 screenA294200Boundary10752 screenA294200Rows10496_10752 :=
  screenA294200Block10496_10624.append screenA294200Block10624_10752

def screenA294200Rows10240_10752 : List CellEndpoint := screenA294200Rows10240_10496++screenA294200Rows10496_10752
theorem screenA294200Block10240_10752 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10240 screenA294200Boundary10752 screenA294200Rows10240_10752 :=
  screenA294200Block10240_10496.append screenA294200Block10496_10752

end V8.RealModel.ScreenGrid
