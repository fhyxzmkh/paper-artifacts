import V8Math.ScreenB599700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB599700Rows10240_10272 : List CellEndpoint := [
  ⟨3754184,4022230⟩,
  ⟨3754135,4022184⟩,
  ⟨3754085,4022138⟩,
  ⟨3754035,4022092⟩,
  ⟨3753986,4022046⟩,
  ⟨3753936,4022000⟩,
  ⟨3753886,4021954⟩,
  ⟨3753837,4021908⟩,
  ⟨3753787,4021862⟩,
  ⟨3753738,4021817⟩,
  ⟨3753688,4021771⟩,
  ⟨3753638,4021725⟩,
  ⟨3753589,4021679⟩,
  ⟨3753539,4021633⟩,
  ⟨3753490,4021587⟩,
  ⟨3753440,4021541⟩,
  ⟨3753391,4021495⟩,
  ⟨3753341,4021449⟩,
  ⟨3753291,4021403⟩,
  ⟨3753242,4021357⟩,
  ⟨3753192,4021311⟩,
  ⟨3753143,4021265⟩,
  ⟨3753093,4021219⟩,
  ⟨3753044,4021174⟩,
  ⟨3752994,4021128⟩,
  ⟨3752945,4021082⟩,
  ⟨3752895,4021036⟩,
  ⟨3752846,4020990⟩,
  ⟨3752796,4020944⟩,
  ⟨3752746,4020898⟩,
  ⟨3752697,4020852⟩,
  ⟨3752647,4020807⟩
]

theorem screenB599700Block10240_10272 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10240 screenB599700Boundary10272 screenB599700Rows10240_10272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 10240 screenB599700Rows10240_10272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows10272_10304 : List CellEndpoint := [
  ⟨3752598,4020761⟩,
  ⟨3752548,4020715⟩,
  ⟨3752499,4020669⟩,
  ⟨3752449,4020623⟩,
  ⟨3752400,4020577⟩,
  ⟨3752350,4020531⟩,
  ⟨3752301,4020486⟩,
  ⟨3752251,4020440⟩,
  ⟨3752202,4020394⟩,
  ⟨3752153,4020348⟩,
  ⟨3752103,4020302⟩,
  ⟨3752054,4020256⟩,
  ⟨3752004,4020211⟩,
  ⟨3751955,4020165⟩,
  ⟨3751905,4020119⟩,
  ⟨3751856,4020073⟩,
  ⟨3751806,4020027⟩,
  ⟨3751757,4019982⟩,
  ⟨3751707,4019936⟩,
  ⟨3751658,4019890⟩,
  ⟨3751609,4019844⟩,
  ⟨3751559,4019798⟩,
  ⟨3751510,4019753⟩,
  ⟨3751460,4019707⟩,
  ⟨3751411,4019661⟩,
  ⟨3751362,4019615⟩,
  ⟨3751312,4019570⟩,
  ⟨3751263,4019524⟩,
  ⟨3751213,4019478⟩,
  ⟨3751164,4019432⟩,
  ⟨3751115,4019387⟩,
  ⟨3751065,4019341⟩
]

theorem screenB599700Block10272_10304 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10272 screenB599700Boundary10304 screenB599700Rows10272_10304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 10272 screenB599700Rows10272_10304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows10304_10336 : List CellEndpoint := [
  ⟨3751016,4019295⟩,
  ⟨3750966,4019249⟩,
  ⟨3750917,4019204⟩,
  ⟨3750868,4019158⟩,
  ⟨3750818,4019112⟩,
  ⟨3750769,4019066⟩,
  ⟨3750720,4019021⟩,
  ⟨3750670,4018975⟩,
  ⟨3750621,4018929⟩,
  ⟨3750572,4018884⟩,
  ⟨3750522,4018838⟩,
  ⟨3750473,4018792⟩,
  ⟨3750424,4018747⟩,
  ⟨3750374,4018701⟩,
  ⟨3750325,4018655⟩,
  ⟨3750276,4018610⟩,
  ⟨3750226,4018564⟩,
  ⟨3750177,4018518⟩,
  ⟨3750128,4018472⟩,
  ⟨3750078,4018427⟩,
  ⟨3750029,4018381⟩,
  ⟨3749980,4018336⟩,
  ⟨3749931,4018290⟩,
  ⟨3749881,4018244⟩,
  ⟨3749832,4018199⟩,
  ⟨3749783,4018153⟩,
  ⟨3749733,4018107⟩,
  ⟨3749684,4018062⟩,
  ⟨3749635,4018016⟩,
  ⟨3749586,4017970⟩,
  ⟨3749536,4017925⟩,
  ⟨3749487,4017879⟩
]

theorem screenB599700Block10304_10336 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10304 screenB599700Boundary10336 screenB599700Rows10304_10336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 10304 screenB599700Rows10304_10336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows10336_10368 : List CellEndpoint := [
  ⟨3749438,4017834⟩,
  ⟨3749389,4017788⟩,
  ⟨3749339,4017742⟩,
  ⟨3749290,4017697⟩,
  ⟨3749241,4017651⟩,
  ⟨3749192,4017606⟩,
  ⟨3749143,4017560⟩,
  ⟨3749093,4017514⟩,
  ⟨3749044,4017469⟩,
  ⟨3748995,4017423⟩,
  ⟨3748946,4017378⟩,
  ⟨3748896,4017332⟩,
  ⟨3748847,4017287⟩,
  ⟨3748798,4017241⟩,
  ⟨3748749,4017195⟩,
  ⟨3748700,4017150⟩,
  ⟨3748650,4017104⟩,
  ⟨3748601,4017059⟩,
  ⟨3748552,4017013⟩,
  ⟨3748503,4016968⟩,
  ⟨3748454,4016922⟩,
  ⟨3748405,4016877⟩,
  ⟨3748355,4016831⟩,
  ⟨3748306,4016786⟩,
  ⟨3748257,4016740⟩,
  ⟨3748208,4016695⟩,
  ⟨3748159,4016649⟩,
  ⟨3748110,4016604⟩,
  ⟨3748060,4016558⟩,
  ⟨3748011,4016513⟩,
  ⟨3747962,4016467⟩,
  ⟨3747913,4016422⟩
]

theorem screenB599700Block10336_10368 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10336 screenB599700Boundary10368 screenB599700Rows10336_10368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 10336 screenB599700Rows10336_10368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows10368_10400 : List CellEndpoint := [
  ⟨3747864,4016376⟩,
  ⟨3747815,4016331⟩,
  ⟨3747766,4016285⟩,
  ⟨3747716,4016240⟩,
  ⟨3747667,4016194⟩,
  ⟨3747618,4016149⟩,
  ⟨3747569,4016103⟩,
  ⟨3747520,4016058⟩,
  ⟨3747471,4016012⟩,
  ⟨3747422,4015967⟩,
  ⟨3747373,4015922⟩,
  ⟨3747324,4015876⟩,
  ⟨3747275,4015831⟩,
  ⟨3747225,4015785⟩,
  ⟨3747176,4015740⟩,
  ⟨3747127,4015694⟩,
  ⟨3747078,4015649⟩,
  ⟨3747029,4015604⟩,
  ⟨3746980,4015558⟩,
  ⟨3746931,4015513⟩,
  ⟨3746882,4015467⟩,
  ⟨3746833,4015422⟩,
  ⟨3746784,4015376⟩,
  ⟨3746735,4015331⟩,
  ⟨3746686,4015286⟩,
  ⟨3746637,4015240⟩,
  ⟨3746588,4015195⟩,
  ⟨3746539,4015150⟩,
  ⟨3746490,4015104⟩,
  ⟨3746441,4015059⟩,
  ⟨3746392,4015013⟩,
  ⟨3746343,4014968⟩
]

theorem screenB599700Block10368_10400 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10368 screenB599700Boundary10400 screenB599700Rows10368_10400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 10368 screenB599700Rows10368_10400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows10400_10432 : List CellEndpoint := [
  ⟨3746294,4014923⟩,
  ⟨3746245,4014877⟩,
  ⟨3746196,4014832⟩,
  ⟨3746147,4014787⟩,
  ⟨3746098,4014741⟩,
  ⟨3746049,4014696⟩,
  ⟨3746000,4014651⟩,
  ⟨3745951,4014605⟩,
  ⟨3745902,4014560⟩,
  ⟨3745853,4014515⟩,
  ⟨3745804,4014469⟩,
  ⟨3745755,4014424⟩,
  ⟨3745706,4014379⟩,
  ⟨3745657,4014333⟩,
  ⟨3745608,4014288⟩,
  ⟨3745559,4014243⟩,
  ⟨3745510,4014197⟩,
  ⟨3745461,4014152⟩,
  ⟨3745412,4014107⟩,
  ⟨3745363,4014062⟩,
  ⟨3745314,4014016⟩,
  ⟨3745265,4013971⟩,
  ⟨3745216,4013926⟩,
  ⟨3745168,4013881⟩,
  ⟨3745119,4013835⟩,
  ⟨3745070,4013790⟩,
  ⟨3745021,4013745⟩,
  ⟨3744972,4013699⟩,
  ⟨3744923,4013654⟩,
  ⟨3744874,4013609⟩,
  ⟨3744825,4013564⟩,
  ⟨3744776,4013518⟩
]

theorem screenB599700Block10400_10432 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10400 screenB599700Boundary10432 screenB599700Rows10400_10432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 10400 screenB599700Rows10400_10432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows10432_10464 : List CellEndpoint := [
  ⟨3744727,4013473⟩,
  ⟨3744679,4013428⟩,
  ⟨3744630,4013383⟩,
  ⟨3744581,4013338⟩,
  ⟨3744532,4013292⟩,
  ⟨3744483,4013247⟩,
  ⟨3744434,4013202⟩,
  ⟨3744385,4013157⟩,
  ⟨3744337,4013112⟩,
  ⟨3744288,4013066⟩,
  ⟨3744239,4013021⟩,
  ⟨3744190,4012976⟩,
  ⟨3744141,4012931⟩,
  ⟨3744092,4012886⟩,
  ⟨3744044,4012840⟩,
  ⟨3743995,4012795⟩,
  ⟨3743946,4012750⟩,
  ⟨3743897,4012705⟩,
  ⟨3743848,4012660⟩,
  ⟨3743799,4012615⟩,
  ⟨3743751,4012569⟩,
  ⟨3743702,4012524⟩,
  ⟨3743653,4012479⟩,
  ⟨3743604,4012434⟩,
  ⟨3743556,4012389⟩,
  ⟨3743507,4012344⟩,
  ⟨3743458,4012299⟩,
  ⟨3743409,4012253⟩,
  ⟨3743360,4012208⟩,
  ⟨3743312,4012163⟩,
  ⟨3743263,4012118⟩,
  ⟨3743214,4012073⟩
]

theorem screenB599700Block10432_10464 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10432 screenB599700Boundary10464 screenB599700Rows10432_10464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 10432 screenB599700Rows10432_10464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows10464_10496 : List CellEndpoint := [
  ⟨3743165,4012028⟩,
  ⟨3743117,4011983⟩,
  ⟨3743068,4011938⟩,
  ⟨3743019,4011892⟩,
  ⟨3742970,4011847⟩,
  ⟨3742922,4011802⟩,
  ⟨3742873,4011757⟩,
  ⟨3742824,4011712⟩,
  ⟨3742775,4011667⟩,
  ⟨3742727,4011622⟩,
  ⟨3742678,4011577⟩,
  ⟨3742629,4011532⟩,
  ⟨3742580,4011487⟩,
  ⟨3742532,4011442⟩,
  ⟨3742483,4011397⟩,
  ⟨3742434,4011352⟩,
  ⟨3742386,4011307⟩,
  ⟨3742337,4011261⟩,
  ⟨3742288,4011216⟩,
  ⟨3742240,4011171⟩,
  ⟨3742191,4011126⟩,
  ⟨3742142,4011081⟩,
  ⟨3742094,4011036⟩,
  ⟨3742045,4010991⟩,
  ⟨3741996,4010946⟩,
  ⟨3741948,4010901⟩,
  ⟨3741899,4010856⟩,
  ⟨3741850,4010811⟩,
  ⟨3741802,4010766⟩,
  ⟨3741753,4010721⟩,
  ⟨3741704,4010676⟩,
  ⟨3741656,4010631⟩
]

theorem screenB599700Block10464_10496 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10464 screenB599700Boundary10496 screenB599700Rows10464_10496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 10464 screenB599700Rows10464_10496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows10496_10528 : List CellEndpoint := [
  ⟨3741607,4010586⟩,
  ⟨3741558,4010541⟩,
  ⟨3741510,4010496⟩,
  ⟨3741461,4010451⟩,
  ⟨3741412,4010406⟩,
  ⟨3741364,4010361⟩,
  ⟨3741315,4010316⟩,
  ⟨3741267,4010271⟩,
  ⟨3741218,4010226⟩,
  ⟨3741169,4010182⟩,
  ⟨3741121,4010137⟩,
  ⟨3741072,4010092⟩,
  ⟨3741024,4010047⟩,
  ⟨3740975,4010002⟩,
  ⟨3740926,4009957⟩,
  ⟨3740878,4009912⟩,
  ⟨3740829,4009867⟩,
  ⟨3740781,4009822⟩,
  ⟨3740732,4009777⟩,
  ⟨3740683,4009732⟩,
  ⟨3740635,4009687⟩,
  ⟨3740586,4009642⟩,
  ⟨3740538,4009597⟩,
  ⟨3740489,4009553⟩,
  ⟨3740441,4009508⟩,
  ⟨3740392,4009463⟩,
  ⟨3740344,4009418⟩,
  ⟨3740295,4009373⟩,
  ⟨3740247,4009328⟩,
  ⟨3740198,4009283⟩,
  ⟨3740149,4009238⟩,
  ⟨3740101,4009194⟩
]

theorem screenB599700Block10496_10528 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10496 screenB599700Boundary10528 screenB599700Rows10496_10528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 10496 screenB599700Rows10496_10528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows10528_10560 : List CellEndpoint := [
  ⟨3740052,4009149⟩,
  ⟨3740004,4009104⟩,
  ⟨3739955,4009059⟩,
  ⟨3739907,4009014⟩,
  ⟨3739858,4008969⟩,
  ⟨3739810,4008924⟩,
  ⟨3739761,4008880⟩,
  ⟨3739713,4008835⟩,
  ⟨3739664,4008790⟩,
  ⟨3739616,4008745⟩,
  ⟨3739568,4008700⟩,
  ⟨3739519,4008655⟩,
  ⟨3739471,4008611⟩,
  ⟨3739422,4008566⟩,
  ⟨3739374,4008521⟩,
  ⟨3739325,4008476⟩,
  ⟨3739277,4008431⟩,
  ⟨3739228,4008387⟩,
  ⟨3739180,4008342⟩,
  ⟨3739131,4008297⟩,
  ⟨3739083,4008252⟩,
  ⟨3739035,4008207⟩,
  ⟨3738986,4008163⟩,
  ⟨3738938,4008118⟩,
  ⟨3738889,4008073⟩,
  ⟨3738841,4008028⟩,
  ⟨3738792,4007983⟩,
  ⟨3738744,4007939⟩,
  ⟨3738696,4007894⟩,
  ⟨3738647,4007849⟩,
  ⟨3738599,4007804⟩,
  ⟨3738550,4007760⟩
]

theorem screenB599700Block10528_10560 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10528 screenB599700Boundary10560 screenB599700Rows10528_10560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 10528 screenB599700Rows10528_10560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows10560_10592 : List CellEndpoint := [
  ⟨3738502,4007715⟩,
  ⟨3738454,4007670⟩,
  ⟨3738405,4007625⟩,
  ⟨3738357,4007581⟩,
  ⟨3738308,4007536⟩,
  ⟨3738260,4007491⟩,
  ⟨3738212,4007447⟩,
  ⟨3738163,4007402⟩,
  ⟨3738115,4007357⟩,
  ⟨3738067,4007312⟩,
  ⟨3738018,4007268⟩,
  ⟨3737970,4007223⟩,
  ⟨3737921,4007178⟩,
  ⟨3737873,4007134⟩,
  ⟨3737825,4007089⟩,
  ⟨3737776,4007044⟩,
  ⟨3737728,4007000⟩,
  ⟨3737680,4006955⟩,
  ⟨3737631,4006910⟩,
  ⟨3737583,4006866⟩,
  ⟨3737535,4006821⟩,
  ⟨3737486,4006776⟩,
  ⟨3737438,4006732⟩,
  ⟨3737390,4006687⟩,
  ⟨3737341,4006642⟩,
  ⟨3737293,4006598⟩,
  ⟨3737245,4006553⟩,
  ⟨3737197,4006508⟩,
  ⟨3737148,4006464⟩,
  ⟨3737100,4006419⟩,
  ⟨3737052,4006374⟩,
  ⟨3737003,4006330⟩
]

theorem screenB599700Block10560_10592 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10560 screenB599700Boundary10592 screenB599700Rows10560_10592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 10560 screenB599700Rows10560_10592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows10592_10624 : List CellEndpoint := [
  ⟨3736955,4006285⟩,
  ⟨3736907,4006240⟩,
  ⟨3736859,4006196⟩,
  ⟨3736810,4006151⟩,
  ⟨3736762,4006107⟩,
  ⟨3736714,4006062⟩,
  ⟨3736665,4006017⟩,
  ⟨3736617,4005973⟩,
  ⟨3736569,4005928⟩,
  ⟨3736521,4005884⟩,
  ⟨3736472,4005839⟩,
  ⟨3736424,4005795⟩,
  ⟨3736376,4005750⟩,
  ⟨3736328,4005705⟩,
  ⟨3736280,4005661⟩,
  ⟨3736231,4005616⟩,
  ⟨3736183,4005572⟩,
  ⟨3736135,4005527⟩,
  ⟨3736087,4005483⟩,
  ⟨3736038,4005438⟩,
  ⟨3735990,4005393⟩,
  ⟨3735942,4005349⟩,
  ⟨3735894,4005304⟩,
  ⟨3735846,4005260⟩,
  ⟨3735797,4005215⟩,
  ⟨3735749,4005171⟩,
  ⟨3735701,4005126⟩,
  ⟨3735653,4005082⟩,
  ⟨3735605,4005037⟩,
  ⟨3735557,4004993⟩,
  ⟨3735508,4004948⟩,
  ⟨3735460,4004904⟩
]

theorem screenB599700Block10592_10624 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10592 screenB599700Boundary10624 screenB599700Rows10592_10624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 10592 screenB599700Rows10592_10624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows10624_10656 : List CellEndpoint := [
  ⟨3735412,4004859⟩,
  ⟨3735364,4004815⟩,
  ⟨3735316,4004770⟩,
  ⟨3735268,4004726⟩,
  ⟨3735219,4004681⟩,
  ⟨3735171,4004637⟩,
  ⟨3735123,4004592⟩,
  ⟨3735075,4004548⟩,
  ⟨3735027,4004503⟩,
  ⟨3734979,4004459⟩,
  ⟨3734931,4004414⟩,
  ⟨3734882,4004370⟩,
  ⟨3734834,4004325⟩,
  ⟨3734786,4004281⟩,
  ⟨3734738,4004236⟩,
  ⟨3734690,4004192⟩,
  ⟨3734642,4004148⟩,
  ⟨3734594,4004103⟩,
  ⟨3734546,4004059⟩,
  ⟨3734498,4004014⟩,
  ⟨3734450,4003970⟩,
  ⟨3734401,4003925⟩,
  ⟨3734353,4003881⟩,
  ⟨3734305,4003837⟩,
  ⟨3734257,4003792⟩,
  ⟨3734209,4003748⟩,
  ⟨3734161,4003703⟩,
  ⟨3734113,4003659⟩,
  ⟨3734065,4003615⟩,
  ⟨3734017,4003570⟩,
  ⟨3733969,4003526⟩,
  ⟨3733921,4003481⟩
]

theorem screenB599700Block10624_10656 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10624 screenB599700Boundary10656 screenB599700Rows10624_10656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 10624 screenB599700Rows10624_10656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows10656_10688 : List CellEndpoint := [
  ⟨3733873,4003437⟩,
  ⟨3733825,4003393⟩,
  ⟨3733777,4003348⟩,
  ⟨3733729,4003304⟩,
  ⟨3733681,4003259⟩,
  ⟨3733633,4003215⟩,
  ⟨3733585,4003171⟩,
  ⟨3733537,4003126⟩,
  ⟨3733489,4003082⟩,
  ⟨3733441,4003038⟩,
  ⟨3733393,4002993⟩,
  ⟨3733345,4002949⟩,
  ⟨3733297,4002905⟩,
  ⟨3733249,4002860⟩,
  ⟨3733201,4002816⟩,
  ⟨3733153,4002772⟩,
  ⟨3733105,4002727⟩,
  ⟨3733057,4002683⟩,
  ⟨3733009,4002639⟩,
  ⟨3732961,4002594⟩,
  ⟨3732913,4002550⟩,
  ⟨3732865,4002506⟩,
  ⟨3732817,4002461⟩,
  ⟨3732769,4002417⟩,
  ⟨3732721,4002373⟩,
  ⟨3732673,4002329⟩,
  ⟨3732625,4002284⟩,
  ⟨3732577,4002240⟩,
  ⟨3732529,4002196⟩,
  ⟨3732481,4002151⟩,
  ⟨3732433,4002107⟩,
  ⟨3732385,4002063⟩
]

theorem screenB599700Block10656_10688 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10656 screenB599700Boundary10688 screenB599700Rows10656_10688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 10656 screenB599700Rows10656_10688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows10688_10720 : List CellEndpoint := [
  ⟨3732338,4002019⟩,
  ⟨3732290,4001974⟩,
  ⟨3732242,4001930⟩,
  ⟨3732194,4001886⟩,
  ⟨3732146,4001842⟩,
  ⟨3732098,4001797⟩,
  ⟨3732050,4001753⟩,
  ⟨3732002,4001709⟩,
  ⟨3731954,4001665⟩,
  ⟨3731906,4001620⟩,
  ⟨3731859,4001576⟩,
  ⟨3731811,4001532⟩,
  ⟨3731763,4001488⟩,
  ⟨3731715,4001444⟩,
  ⟨3731667,4001399⟩,
  ⟨3731619,4001355⟩,
  ⟨3731571,4001311⟩,
  ⟨3731523,4001267⟩,
  ⟨3731476,4001223⟩,
  ⟨3731428,4001178⟩,
  ⟨3731380,4001134⟩,
  ⟨3731332,4001090⟩,
  ⟨3731284,4001046⟩,
  ⟨3731236,4001002⟩,
  ⟨3731188,4000957⟩,
  ⟨3731141,4000913⟩,
  ⟨3731093,4000869⟩,
  ⟨3731045,4000825⟩,
  ⟨3730997,4000781⟩,
  ⟨3730949,4000737⟩,
  ⟨3730901,4000692⟩,
  ⟨3730854,4000648⟩
]

theorem screenB599700Block10688_10720 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10688 screenB599700Boundary10720 screenB599700Rows10688_10720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 10688 screenB599700Rows10688_10720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows10720_10752 : List CellEndpoint := [
  ⟨3730806,4000604⟩,
  ⟨3730758,4000560⟩,
  ⟨3730710,4000516⟩,
  ⟨3730662,4000472⟩,
  ⟨3730615,4000428⟩,
  ⟨3730567,4000383⟩,
  ⟨3730519,4000339⟩,
  ⟨3730471,4000295⟩,
  ⟨3730423,4000251⟩,
  ⟨3730376,4000207⟩,
  ⟨3730328,4000163⟩,
  ⟨3730280,4000119⟩,
  ⟨3730232,4000075⟩,
  ⟨3730185,4000031⟩,
  ⟨3730137,3999986⟩,
  ⟨3730089,3999942⟩,
  ⟨3730041,3999898⟩,
  ⟨3729994,3999854⟩,
  ⟨3729946,3999810⟩,
  ⟨3729898,3999766⟩,
  ⟨3729850,3999722⟩,
  ⟨3729803,3999678⟩,
  ⟨3729755,3999634⟩,
  ⟨3729707,3999590⟩,
  ⟨3729659,3999546⟩,
  ⟨3729612,3999502⟩,
  ⟨3729564,3999458⟩,
  ⟨3729516,3999414⟩,
  ⟨3729469,3999369⟩,
  ⟨3729421,3999325⟩,
  ⟨3729373,3999281⟩,
  ⟨3729325,3999237⟩
]

theorem screenB599700Block10720_10752 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10720 screenB599700Boundary10752 screenB599700Rows10720_10752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 10720 screenB599700Rows10720_10752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows10752_10784 : List CellEndpoint := [
  ⟨3729278,3999193⟩,
  ⟨3729230,3999149⟩,
  ⟨3729182,3999105⟩,
  ⟨3729135,3999061⟩,
  ⟨3729087,3999017⟩,
  ⟨3729039,3998973⟩,
  ⟨3728992,3998929⟩,
  ⟨3728944,3998885⟩,
  ⟨3728896,3998841⟩,
  ⟨3728849,3998797⟩,
  ⟨3728801,3998753⟩,
  ⟨3728753,3998709⟩,
  ⟨3728706,3998665⟩,
  ⟨3728658,3998621⟩,
  ⟨3728610,3998577⟩,
  ⟨3728563,3998533⟩,
  ⟨3728515,3998489⟩,
  ⟨3728467,3998445⟩,
  ⟨3728420,3998401⟩,
  ⟨3728372,3998357⟩,
  ⟨3728325,3998314⟩,
  ⟨3728277,3998270⟩,
  ⟨3728229,3998226⟩,
  ⟨3728182,3998182⟩,
  ⟨3728134,3998138⟩,
  ⟨3728087,3998094⟩,
  ⟨3728039,3998050⟩,
  ⟨3727991,3998006⟩,
  ⟨3727944,3997962⟩,
  ⟨3727896,3997918⟩,
  ⟨3727849,3997874⟩,
  ⟨3727801,3997830⟩
]

theorem screenB599700Block10752_10784 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10752 screenB599700Boundary10784 screenB599700Rows10752_10784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 10752 screenB599700Rows10752_10784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows10784_10816 : List CellEndpoint := [
  ⟨3727753,3997786⟩,
  ⟨3727706,3997742⟩,
  ⟨3727658,3997698⟩,
  ⟨3727611,3997655⟩,
  ⟨3727563,3997611⟩,
  ⟨3727516,3997567⟩,
  ⟨3727468,3997523⟩,
  ⟨3727420,3997479⟩,
  ⟨3727373,3997435⟩,
  ⟨3727325,3997391⟩,
  ⟨3727278,3997347⟩,
  ⟨3727230,3997304⟩,
  ⟨3727183,3997260⟩,
  ⟨3727135,3997216⟩,
  ⟨3727088,3997172⟩,
  ⟨3727040,3997128⟩,
  ⟨3726993,3997084⟩,
  ⟨3726945,3997040⟩,
  ⟨3726898,3996996⟩,
  ⟨3726850,3996953⟩,
  ⟨3726803,3996909⟩,
  ⟨3726755,3996865⟩,
  ⟨3726708,3996821⟩,
  ⟨3726660,3996777⟩,
  ⟨3726613,3996733⟩,
  ⟨3726565,3996690⟩,
  ⟨3726518,3996646⟩,
  ⟨3726470,3996602⟩,
  ⟨3726423,3996558⟩,
  ⟨3726375,3996514⟩,
  ⟨3726328,3996471⟩,
  ⟨3726280,3996427⟩
]

theorem screenB599700Block10784_10816 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10784 screenB599700Boundary10816 screenB599700Rows10784_10816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 10784 screenB599700Rows10784_10816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows10816_10848 : List CellEndpoint := [
  ⟨3726233,3996383⟩,
  ⟨3726185,3996339⟩,
  ⟨3726138,3996295⟩,
  ⟨3726090,3996252⟩,
  ⟨3726043,3996208⟩,
  ⟨3725996,3996164⟩,
  ⟨3725948,3996120⟩,
  ⟨3725901,3996077⟩,
  ⟨3725853,3996033⟩,
  ⟨3725806,3995989⟩,
  ⟨3725758,3995945⟩,
  ⟨3725711,3995901⟩,
  ⟨3725664,3995858⟩,
  ⟨3725616,3995814⟩,
  ⟨3725569,3995770⟩,
  ⟨3725521,3995726⟩,
  ⟨3725474,3995683⟩,
  ⟨3725426,3995639⟩,
  ⟨3725379,3995595⟩,
  ⟨3725332,3995552⟩,
  ⟨3725284,3995508⟩,
  ⟨3725237,3995464⟩,
  ⟨3725190,3995420⟩,
  ⟨3725142,3995377⟩,
  ⟨3725095,3995333⟩,
  ⟨3725047,3995289⟩,
  ⟨3725000,3995246⟩,
  ⟨3724953,3995202⟩,
  ⟨3724905,3995158⟩,
  ⟨3724858,3995114⟩,
  ⟨3724811,3995071⟩,
  ⟨3724763,3995027⟩
]

theorem screenB599700Block10816_10848 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10816 screenB599700Boundary10848 screenB599700Rows10816_10848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 10816 screenB599700Rows10816_10848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows10848_10880 : List CellEndpoint := [
  ⟨3724716,3994983⟩,
  ⟨3724669,3994940⟩,
  ⟨3724621,3994896⟩,
  ⟨3724574,3994852⟩,
  ⟨3724527,3994809⟩,
  ⟨3724479,3994765⟩,
  ⟨3724432,3994721⟩,
  ⟨3724385,3994678⟩,
  ⟨3724337,3994634⟩,
  ⟨3724290,3994590⟩,
  ⟨3724243,3994547⟩,
  ⟨3724195,3994503⟩,
  ⟨3724148,3994459⟩,
  ⟨3724101,3994416⟩,
  ⟨3724053,3994372⟩,
  ⟨3724006,3994329⟩,
  ⟨3723959,3994285⟩,
  ⟨3723911,3994241⟩,
  ⟨3723864,3994198⟩,
  ⟨3723817,3994154⟩,
  ⟨3723770,3994111⟩,
  ⟨3723722,3994067⟩,
  ⟨3723675,3994023⟩,
  ⟨3723628,3993980⟩,
  ⟨3723581,3993936⟩,
  ⟨3723533,3993893⟩,
  ⟨3723486,3993849⟩,
  ⟨3723439,3993805⟩,
  ⟨3723392,3993762⟩,
  ⟨3723344,3993718⟩,
  ⟨3723297,3993675⟩,
  ⟨3723250,3993631⟩
]

theorem screenB599700Block10848_10880 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10848 screenB599700Boundary10880 screenB599700Rows10848_10880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 10848 screenB599700Rows10848_10880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows10880_10912 : List CellEndpoint := [
  ⟨3723203,3993587⟩,
  ⟨3723155,3993544⟩,
  ⟨3723108,3993500⟩,
  ⟨3723061,3993457⟩,
  ⟨3723014,3993413⟩,
  ⟨3722966,3993370⟩,
  ⟨3722919,3993326⟩,
  ⟨3722872,3993283⟩,
  ⟨3722825,3993239⟩,
  ⟨3722778,3993196⟩,
  ⟨3722730,3993152⟩,
  ⟨3722683,3993108⟩,
  ⟨3722636,3993065⟩,
  ⟨3722589,3993021⟩,
  ⟨3722542,3992978⟩,
  ⟨3722494,3992934⟩,
  ⟨3722447,3992891⟩,
  ⟨3722400,3992847⟩,
  ⟨3722353,3992804⟩,
  ⟨3722306,3992760⟩,
  ⟨3722259,3992717⟩,
  ⟨3722211,3992673⟩,
  ⟨3722164,3992630⟩,
  ⟨3722117,3992586⟩,
  ⟨3722070,3992543⟩,
  ⟨3722023,3992499⟩,
  ⟨3721976,3992456⟩,
  ⟨3721928,3992413⟩,
  ⟨3721881,3992369⟩,
  ⟨3721834,3992326⟩,
  ⟨3721787,3992282⟩,
  ⟨3721740,3992239⟩
]

theorem screenB599700Block10880_10912 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10880 screenB599700Boundary10912 screenB599700Rows10880_10912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 10880 screenB599700Rows10880_10912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows10912_10944 : List CellEndpoint := [
  ⟨3721693,3992195⟩,
  ⟨3721646,3992152⟩,
  ⟨3721598,3992108⟩,
  ⟨3721551,3992065⟩,
  ⟨3721504,3992021⟩,
  ⟨3721457,3991978⟩,
  ⟨3721410,3991935⟩,
  ⟨3721363,3991891⟩,
  ⟨3721316,3991848⟩,
  ⟨3721269,3991804⟩,
  ⟨3721222,3991761⟩,
  ⟨3721175,3991717⟩,
  ⟨3721127,3991674⟩,
  ⟨3721080,3991631⟩,
  ⟨3721033,3991587⟩,
  ⟨3720986,3991544⟩,
  ⟨3720939,3991500⟩,
  ⟨3720892,3991457⟩,
  ⟨3720845,3991414⟩,
  ⟨3720798,3991370⟩,
  ⟨3720751,3991327⟩,
  ⟨3720704,3991284⟩,
  ⟨3720657,3991240⟩,
  ⟨3720610,3991197⟩,
  ⟨3720563,3991153⟩,
  ⟨3720516,3991110⟩,
  ⟨3720469,3991067⟩,
  ⟨3720422,3991023⟩,
  ⟨3720375,3990980⟩,
  ⟨3720328,3990937⟩,
  ⟨3720281,3990893⟩,
  ⟨3720234,3990850⟩
]

theorem screenB599700Block10912_10944 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10912 screenB599700Boundary10944 screenB599700Rows10912_10944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 10912 screenB599700Rows10912_10944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows10944_10976 : List CellEndpoint := [
  ⟨3720187,3990807⟩,
  ⟨3720140,3990763⟩,
  ⟨3720093,3990720⟩,
  ⟨3720046,3990677⟩,
  ⟨3719999,3990633⟩,
  ⟨3719952,3990590⟩,
  ⟨3719905,3990547⟩,
  ⟨3719858,3990503⟩,
  ⟨3719811,3990460⟩,
  ⟨3719764,3990417⟩,
  ⟨3719717,3990373⟩,
  ⟨3719670,3990330⟩,
  ⟨3719623,3990287⟩,
  ⟨3719576,3990243⟩,
  ⟨3719529,3990200⟩,
  ⟨3719482,3990157⟩,
  ⟨3719435,3990114⟩,
  ⟨3719388,3990070⟩,
  ⟨3719341,3990027⟩,
  ⟨3719294,3989984⟩,
  ⟨3719247,3989941⟩,
  ⟨3719200,3989897⟩,
  ⟨3719153,3989854⟩,
  ⟨3719106,3989811⟩,
  ⟨3719059,3989767⟩,
  ⟨3719012,3989724⟩,
  ⟨3718965,3989681⟩,
  ⟨3718918,3989638⟩,
  ⟨3718872,3989595⟩,
  ⟨3718825,3989551⟩,
  ⟨3718778,3989508⟩,
  ⟨3718731,3989465⟩
]

theorem screenB599700Block10944_10976 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10944 screenB599700Boundary10976 screenB599700Rows10944_10976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 10944 screenB599700Rows10944_10976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows10976_11008 : List CellEndpoint := [
  ⟨3718684,3989422⟩,
  ⟨3718637,3989378⟩,
  ⟨3718590,3989335⟩,
  ⟨3718543,3989292⟩,
  ⟨3718496,3989249⟩,
  ⟨3718450,3989206⟩,
  ⟨3718403,3989162⟩,
  ⟨3718356,3989119⟩,
  ⟨3718309,3989076⟩,
  ⟨3718262,3989033⟩,
  ⟨3718215,3988990⟩,
  ⟨3718168,3988946⟩,
  ⟨3718121,3988903⟩,
  ⟨3718075,3988860⟩,
  ⟨3718028,3988817⟩,
  ⟨3717981,3988774⟩,
  ⟨3717934,3988730⟩,
  ⟨3717887,3988687⟩,
  ⟨3717840,3988644⟩,
  ⟨3717794,3988601⟩,
  ⟨3717747,3988558⟩,
  ⟨3717700,3988515⟩,
  ⟨3717653,3988471⟩,
  ⟨3717606,3988428⟩,
  ⟨3717559,3988385⟩,
  ⟨3717513,3988342⟩,
  ⟨3717466,3988299⟩,
  ⟨3717419,3988256⟩,
  ⟨3717372,3988213⟩,
  ⟨3717325,3988170⟩,
  ⟨3717279,3988126⟩,
  ⟨3717232,3988083⟩
]

theorem screenB599700Block10976_11008 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10976 screenB599700Boundary11008 screenB599700Rows10976_11008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 10976 screenB599700Rows10976_11008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows11008_11040 : List CellEndpoint := [
  ⟨3717185,3988040⟩,
  ⟨3717138,3987997⟩,
  ⟨3717091,3987954⟩,
  ⟨3717045,3987911⟩,
  ⟨3716998,3987868⟩,
  ⟨3716951,3987825⟩,
  ⟨3716904,3987782⟩,
  ⟨3716858,3987738⟩,
  ⟨3716811,3987695⟩,
  ⟨3716764,3987652⟩,
  ⟨3716717,3987609⟩,
  ⟨3716670,3987566⟩,
  ⟨3716624,3987523⟩,
  ⟨3716577,3987480⟩,
  ⟨3716530,3987437⟩,
  ⟨3716483,3987394⟩,
  ⟨3716437,3987351⟩,
  ⟨3716390,3987308⟩,
  ⟨3716343,3987265⟩,
  ⟨3716297,3987222⟩,
  ⟨3716250,3987179⟩,
  ⟨3716203,3987136⟩,
  ⟨3716156,3987093⟩,
  ⟨3716110,3987050⟩,
  ⟨3716063,3987006⟩,
  ⟨3716016,3986963⟩,
  ⟨3715970,3986920⟩,
  ⟨3715923,3986877⟩,
  ⟨3715876,3986834⟩,
  ⟨3715829,3986791⟩,
  ⟨3715783,3986748⟩,
  ⟨3715736,3986705⟩
]

theorem screenB599700Block11008_11040 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11008 screenB599700Boundary11040 screenB599700Rows11008_11040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 11008 screenB599700Rows11008_11040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows11040_11072 : List CellEndpoint := [
  ⟨3715689,3986662⟩,
  ⟨3715643,3986619⟩,
  ⟨3715596,3986576⟩,
  ⟨3715549,3986533⟩,
  ⟨3715503,3986490⟩,
  ⟨3715456,3986447⟩,
  ⟨3715409,3986404⟩,
  ⟨3715363,3986361⟩,
  ⟨3715316,3986318⟩,
  ⟨3715269,3986275⟩,
  ⟨3715223,3986233⟩,
  ⟨3715176,3986190⟩,
  ⟨3715129,3986147⟩,
  ⟨3715083,3986104⟩,
  ⟨3715036,3986061⟩,
  ⟨3714990,3986018⟩,
  ⟨3714943,3985975⟩,
  ⟨3714896,3985932⟩,
  ⟨3714850,3985889⟩,
  ⟨3714803,3985846⟩,
  ⟨3714756,3985803⟩,
  ⟨3714710,3985760⟩,
  ⟨3714663,3985717⟩,
  ⟨3714617,3985674⟩,
  ⟨3714570,3985631⟩,
  ⟨3714523,3985588⟩,
  ⟨3714477,3985545⟩,
  ⟨3714430,3985503⟩,
  ⟨3714384,3985460⟩,
  ⟨3714337,3985417⟩,
  ⟨3714290,3985374⟩,
  ⟨3714244,3985331⟩
]

theorem screenB599700Block11040_11072 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11040 screenB599700Boundary11072 screenB599700Rows11040_11072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 11040 screenB599700Rows11040_11072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows11072_11104 : List CellEndpoint := [
  ⟨3714197,3985288⟩,
  ⟨3714151,3985245⟩,
  ⟨3714104,3985202⟩,
  ⟨3714058,3985159⟩,
  ⟨3714011,3985117⟩,
  ⟨3713964,3985074⟩,
  ⟨3713918,3985031⟩,
  ⟨3713871,3984988⟩,
  ⟨3713825,3984945⟩,
  ⟨3713778,3984902⟩,
  ⟨3713732,3984859⟩,
  ⟨3713685,3984817⟩,
  ⟨3713639,3984774⟩,
  ⟨3713592,3984731⟩,
  ⟨3713546,3984688⟩,
  ⟨3713499,3984645⟩,
  ⟨3713453,3984602⟩,
  ⟨3713406,3984559⟩,
  ⟨3713360,3984517⟩,
  ⟨3713313,3984474⟩,
  ⟨3713267,3984431⟩,
  ⟨3713220,3984388⟩,
  ⟨3713174,3984345⟩,
  ⟨3713127,3984303⟩,
  ⟨3713081,3984260⟩,
  ⟨3713034,3984217⟩,
  ⟨3712988,3984174⟩,
  ⟨3712941,3984131⟩,
  ⟨3712895,3984089⟩,
  ⟨3712848,3984046⟩,
  ⟨3712802,3984003⟩,
  ⟨3712755,3983960⟩
]

theorem screenB599700Block11072_11104 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11072 screenB599700Boundary11104 screenB599700Rows11072_11104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 11072 screenB599700Rows11072_11104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows11104_11136 : List CellEndpoint := [
  ⟨3712709,3983917⟩,
  ⟨3712662,3983875⟩,
  ⟨3712616,3983832⟩,
  ⟨3712569,3983789⟩,
  ⟨3712523,3983746⟩,
  ⟨3712476,3983704⟩,
  ⟨3712430,3983661⟩,
  ⟨3712384,3983618⟩,
  ⟨3712337,3983575⟩,
  ⟨3712291,3983532⟩,
  ⟨3712244,3983490⟩,
  ⟨3712198,3983447⟩,
  ⟨3712151,3983404⟩,
  ⟨3712105,3983362⟩,
  ⟨3712059,3983319⟩,
  ⟨3712012,3983276⟩,
  ⟨3711966,3983233⟩,
  ⟨3711919,3983191⟩,
  ⟨3711873,3983148⟩,
  ⟨3711827,3983105⟩,
  ⟨3711780,3983062⟩,
  ⟨3711734,3983020⟩,
  ⟨3711687,3982977⟩,
  ⟨3711641,3982934⟩,
  ⟨3711595,3982892⟩,
  ⟨3711548,3982849⟩,
  ⟨3711502,3982806⟩,
  ⟨3711456,3982764⟩,
  ⟨3711409,3982721⟩,
  ⟨3711363,3982678⟩,
  ⟨3711317,3982636⟩,
  ⟨3711270,3982593⟩
]

theorem screenB599700Block11104_11136 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11104 screenB599700Boundary11136 screenB599700Rows11104_11136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 11104 screenB599700Rows11104_11136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows11136_11168 : List CellEndpoint := [
  ⟨3711224,3982550⟩,
  ⟨3711177,3982508⟩,
  ⟨3711131,3982465⟩,
  ⟨3711085,3982422⟩,
  ⟨3711038,3982380⟩,
  ⟨3710992,3982337⟩,
  ⟨3710946,3982294⟩,
  ⟨3710899,3982252⟩,
  ⟨3710853,3982209⟩,
  ⟨3710807,3982166⟩,
  ⟨3710760,3982124⟩,
  ⟨3710714,3982081⟩,
  ⟨3710668,3982038⟩,
  ⟨3710621,3981996⟩,
  ⟨3710575,3981953⟩,
  ⟨3710529,3981911⟩,
  ⟨3710482,3981868⟩,
  ⟨3710436,3981825⟩,
  ⟨3710390,3981783⟩,
  ⟨3710344,3981740⟩,
  ⟨3710297,3981697⟩,
  ⟨3710251,3981655⟩,
  ⟨3710205,3981612⟩,
  ⟨3710158,3981570⟩,
  ⟨3710112,3981527⟩,
  ⟨3710066,3981484⟩,
  ⟨3710020,3981442⟩,
  ⟨3709973,3981399⟩,
  ⟨3709927,3981357⟩,
  ⟨3709881,3981314⟩,
  ⟨3709835,3981272⟩,
  ⟨3709788,3981229⟩
]

theorem screenB599700Block11136_11168 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11136 screenB599700Boundary11168 screenB599700Rows11136_11168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 11136 screenB599700Rows11136_11168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows11168_11200 : List CellEndpoint := [
  ⟨3709742,3981186⟩,
  ⟨3709696,3981144⟩,
  ⟨3709650,3981101⟩,
  ⟨3709603,3981059⟩,
  ⟨3709557,3981016⟩,
  ⟨3709511,3980974⟩,
  ⟨3709465,3980931⟩,
  ⟨3709418,3980889⟩,
  ⟨3709372,3980846⟩,
  ⟨3709326,3980804⟩,
  ⟨3709280,3980761⟩,
  ⟨3709233,3980719⟩,
  ⟨3709187,3980676⟩,
  ⟨3709141,3980633⟩,
  ⟨3709095,3980591⟩,
  ⟨3709049,3980548⟩,
  ⟨3709002,3980506⟩,
  ⟨3708956,3980463⟩,
  ⟨3708910,3980421⟩,
  ⟨3708864,3980378⟩,
  ⟨3708818,3980336⟩,
  ⟨3708771,3980293⟩,
  ⟨3708725,3980251⟩,
  ⟨3708679,3980208⟩,
  ⟨3708633,3980166⟩,
  ⟨3708587,3980124⟩,
  ⟨3708541,3980081⟩,
  ⟨3708494,3980039⟩,
  ⟨3708448,3979996⟩,
  ⟨3708402,3979954⟩,
  ⟨3708356,3979911⟩,
  ⟨3708310,3979869⟩
]

theorem screenB599700Block11168_11200 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11168 screenB599700Boundary11200 screenB599700Rows11168_11200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 11168 screenB599700Rows11168_11200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows11200_11232 : List CellEndpoint := [
  ⟨3708264,3979826⟩,
  ⟨3708218,3979784⟩,
  ⟨3708171,3979741⟩,
  ⟨3708125,3979699⟩,
  ⟨3708079,3979656⟩,
  ⟨3708033,3979614⟩,
  ⟨3707987,3979572⟩,
  ⟨3707941,3979529⟩,
  ⟨3707895,3979487⟩,
  ⟨3707849,3979444⟩,
  ⟨3707802,3979402⟩,
  ⟨3707756,3979359⟩,
  ⟨3707710,3979317⟩,
  ⟨3707664,3979275⟩,
  ⟨3707618,3979232⟩,
  ⟨3707572,3979190⟩,
  ⟨3707526,3979147⟩,
  ⟨3707480,3979105⟩,
  ⟨3707434,3979063⟩,
  ⟨3707388,3979020⟩,
  ⟨3707342,3978978⟩,
  ⟨3707296,3978936⟩,
  ⟨3707249,3978893⟩,
  ⟨3707203,3978851⟩,
  ⟨3707157,3978808⟩,
  ⟨3707111,3978766⟩,
  ⟨3707065,3978724⟩,
  ⟨3707019,3978681⟩,
  ⟨3706973,3978639⟩,
  ⟨3706927,3978597⟩,
  ⟨3706881,3978554⟩,
  ⟨3706835,3978512⟩
]

theorem screenB599700Block11200_11232 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11200 screenB599700Boundary11232 screenB599700Rows11200_11232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 11200 screenB599700Rows11200_11232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows11232_11264 : List CellEndpoint := [
  ⟨3706789,3978470⟩,
  ⟨3706743,3978427⟩,
  ⟨3706697,3978385⟩,
  ⟨3706651,3978342⟩,
  ⟨3706605,3978300⟩,
  ⟨3706559,3978258⟩,
  ⟨3706513,3978215⟩,
  ⟨3706467,3978173⟩,
  ⟨3706421,3978131⟩,
  ⟨3706375,3978089⟩,
  ⟨3706329,3978046⟩,
  ⟨3706283,3978004⟩,
  ⟨3706237,3977962⟩,
  ⟨3706191,3977919⟩,
  ⟨3706145,3977877⟩,
  ⟨3706099,3977835⟩,
  ⟨3706053,3977792⟩,
  ⟨3706007,3977750⟩,
  ⟨3705961,3977708⟩,
  ⟨3705915,3977666⟩,
  ⟨3705869,3977623⟩,
  ⟨3705823,3977581⟩,
  ⟨3705777,3977539⟩,
  ⟨3705731,3977496⟩,
  ⟨3705685,3977454⟩,
  ⟨3705639,3977412⟩,
  ⟨3705593,3977370⟩,
  ⟨3705547,3977327⟩,
  ⟨3705501,3977285⟩,
  ⟨3705455,3977243⟩,
  ⟨3705410,3977201⟩,
  ⟨3705364,3977158⟩
]

theorem screenB599700Block11232_11264 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11232 screenB599700Boundary11264 screenB599700Rows11232_11264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 11232 screenB599700Rows11232_11264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows10240_10304 : List CellEndpoint := screenB599700Rows10240_10272++screenB599700Rows10272_10304
theorem screenB599700Block10240_10304 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10240 screenB599700Boundary10304 screenB599700Rows10240_10304 :=
  screenB599700Block10240_10272.append screenB599700Block10272_10304

def screenB599700Rows10304_10368 : List CellEndpoint := screenB599700Rows10304_10336++screenB599700Rows10336_10368
theorem screenB599700Block10304_10368 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10304 screenB599700Boundary10368 screenB599700Rows10304_10368 :=
  screenB599700Block10304_10336.append screenB599700Block10336_10368

def screenB599700Rows10240_10368 : List CellEndpoint := screenB599700Rows10240_10304++screenB599700Rows10304_10368
theorem screenB599700Block10240_10368 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10240 screenB599700Boundary10368 screenB599700Rows10240_10368 :=
  screenB599700Block10240_10304.append screenB599700Block10304_10368

def screenB599700Rows10368_10432 : List CellEndpoint := screenB599700Rows10368_10400++screenB599700Rows10400_10432
theorem screenB599700Block10368_10432 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10368 screenB599700Boundary10432 screenB599700Rows10368_10432 :=
  screenB599700Block10368_10400.append screenB599700Block10400_10432

def screenB599700Rows10432_10496 : List CellEndpoint := screenB599700Rows10432_10464++screenB599700Rows10464_10496
theorem screenB599700Block10432_10496 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10432 screenB599700Boundary10496 screenB599700Rows10432_10496 :=
  screenB599700Block10432_10464.append screenB599700Block10464_10496

def screenB599700Rows10368_10496 : List CellEndpoint := screenB599700Rows10368_10432++screenB599700Rows10432_10496
theorem screenB599700Block10368_10496 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10368 screenB599700Boundary10496 screenB599700Rows10368_10496 :=
  screenB599700Block10368_10432.append screenB599700Block10432_10496

def screenB599700Rows10240_10496 : List CellEndpoint := screenB599700Rows10240_10368++screenB599700Rows10368_10496
theorem screenB599700Block10240_10496 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10240 screenB599700Boundary10496 screenB599700Rows10240_10496 :=
  screenB599700Block10240_10368.append screenB599700Block10368_10496

def screenB599700Rows10496_10560 : List CellEndpoint := screenB599700Rows10496_10528++screenB599700Rows10528_10560
theorem screenB599700Block10496_10560 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10496 screenB599700Boundary10560 screenB599700Rows10496_10560 :=
  screenB599700Block10496_10528.append screenB599700Block10528_10560

def screenB599700Rows10560_10624 : List CellEndpoint := screenB599700Rows10560_10592++screenB599700Rows10592_10624
theorem screenB599700Block10560_10624 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10560 screenB599700Boundary10624 screenB599700Rows10560_10624 :=
  screenB599700Block10560_10592.append screenB599700Block10592_10624

def screenB599700Rows10496_10624 : List CellEndpoint := screenB599700Rows10496_10560++screenB599700Rows10560_10624
theorem screenB599700Block10496_10624 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10496 screenB599700Boundary10624 screenB599700Rows10496_10624 :=
  screenB599700Block10496_10560.append screenB599700Block10560_10624

def screenB599700Rows10624_10688 : List CellEndpoint := screenB599700Rows10624_10656++screenB599700Rows10656_10688
theorem screenB599700Block10624_10688 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10624 screenB599700Boundary10688 screenB599700Rows10624_10688 :=
  screenB599700Block10624_10656.append screenB599700Block10656_10688

def screenB599700Rows10688_10752 : List CellEndpoint := screenB599700Rows10688_10720++screenB599700Rows10720_10752
theorem screenB599700Block10688_10752 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10688 screenB599700Boundary10752 screenB599700Rows10688_10752 :=
  screenB599700Block10688_10720.append screenB599700Block10720_10752

def screenB599700Rows10624_10752 : List CellEndpoint := screenB599700Rows10624_10688++screenB599700Rows10688_10752
theorem screenB599700Block10624_10752 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10624 screenB599700Boundary10752 screenB599700Rows10624_10752 :=
  screenB599700Block10624_10688.append screenB599700Block10688_10752

def screenB599700Rows10496_10752 : List CellEndpoint := screenB599700Rows10496_10624++screenB599700Rows10624_10752
theorem screenB599700Block10496_10752 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10496 screenB599700Boundary10752 screenB599700Rows10496_10752 :=
  screenB599700Block10496_10624.append screenB599700Block10624_10752

def screenB599700Rows10240_10752 : List CellEndpoint := screenB599700Rows10240_10496++screenB599700Rows10496_10752
theorem screenB599700Block10240_10752 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10240 screenB599700Boundary10752 screenB599700Rows10240_10752 :=
  screenB599700Block10240_10496.append screenB599700Block10496_10752

def screenB599700Rows10752_10816 : List CellEndpoint := screenB599700Rows10752_10784++screenB599700Rows10784_10816
theorem screenB599700Block10752_10816 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10752 screenB599700Boundary10816 screenB599700Rows10752_10816 :=
  screenB599700Block10752_10784.append screenB599700Block10784_10816

def screenB599700Rows10816_10880 : List CellEndpoint := screenB599700Rows10816_10848++screenB599700Rows10848_10880
theorem screenB599700Block10816_10880 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10816 screenB599700Boundary10880 screenB599700Rows10816_10880 :=
  screenB599700Block10816_10848.append screenB599700Block10848_10880

def screenB599700Rows10752_10880 : List CellEndpoint := screenB599700Rows10752_10816++screenB599700Rows10816_10880
theorem screenB599700Block10752_10880 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10752 screenB599700Boundary10880 screenB599700Rows10752_10880 :=
  screenB599700Block10752_10816.append screenB599700Block10816_10880

def screenB599700Rows10880_10944 : List CellEndpoint := screenB599700Rows10880_10912++screenB599700Rows10912_10944
theorem screenB599700Block10880_10944 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10880 screenB599700Boundary10944 screenB599700Rows10880_10944 :=
  screenB599700Block10880_10912.append screenB599700Block10912_10944

def screenB599700Rows10944_11008 : List CellEndpoint := screenB599700Rows10944_10976++screenB599700Rows10976_11008
theorem screenB599700Block10944_11008 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10944 screenB599700Boundary11008 screenB599700Rows10944_11008 :=
  screenB599700Block10944_10976.append screenB599700Block10976_11008

def screenB599700Rows10880_11008 : List CellEndpoint := screenB599700Rows10880_10944++screenB599700Rows10944_11008
theorem screenB599700Block10880_11008 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10880 screenB599700Boundary11008 screenB599700Rows10880_11008 :=
  screenB599700Block10880_10944.append screenB599700Block10944_11008

def screenB599700Rows10752_11008 : List CellEndpoint := screenB599700Rows10752_10880++screenB599700Rows10880_11008
theorem screenB599700Block10752_11008 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10752 screenB599700Boundary11008 screenB599700Rows10752_11008 :=
  screenB599700Block10752_10880.append screenB599700Block10880_11008

def screenB599700Rows11008_11072 : List CellEndpoint := screenB599700Rows11008_11040++screenB599700Rows11040_11072
theorem screenB599700Block11008_11072 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11008 screenB599700Boundary11072 screenB599700Rows11008_11072 :=
  screenB599700Block11008_11040.append screenB599700Block11040_11072

def screenB599700Rows11072_11136 : List CellEndpoint := screenB599700Rows11072_11104++screenB599700Rows11104_11136
theorem screenB599700Block11072_11136 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11072 screenB599700Boundary11136 screenB599700Rows11072_11136 :=
  screenB599700Block11072_11104.append screenB599700Block11104_11136

def screenB599700Rows11008_11136 : List CellEndpoint := screenB599700Rows11008_11072++screenB599700Rows11072_11136
theorem screenB599700Block11008_11136 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11008 screenB599700Boundary11136 screenB599700Rows11008_11136 :=
  screenB599700Block11008_11072.append screenB599700Block11072_11136

def screenB599700Rows11136_11200 : List CellEndpoint := screenB599700Rows11136_11168++screenB599700Rows11168_11200
theorem screenB599700Block11136_11200 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11136 screenB599700Boundary11200 screenB599700Rows11136_11200 :=
  screenB599700Block11136_11168.append screenB599700Block11168_11200

def screenB599700Rows11200_11264 : List CellEndpoint := screenB599700Rows11200_11232++screenB599700Rows11232_11264
theorem screenB599700Block11200_11264 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11200 screenB599700Boundary11264 screenB599700Rows11200_11264 :=
  screenB599700Block11200_11232.append screenB599700Block11232_11264

def screenB599700Rows11136_11264 : List CellEndpoint := screenB599700Rows11136_11200++screenB599700Rows11200_11264
theorem screenB599700Block11136_11264 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11136 screenB599700Boundary11264 screenB599700Rows11136_11264 :=
  screenB599700Block11136_11200.append screenB599700Block11200_11264

def screenB599700Rows11008_11264 : List CellEndpoint := screenB599700Rows11008_11136++screenB599700Rows11136_11264
theorem screenB599700Block11008_11264 : GridCertificateBlock screenB599700Parameters screenB599700Boundary11008 screenB599700Boundary11264 screenB599700Rows11008_11264 :=
  screenB599700Block11008_11136.append screenB599700Block11136_11264

def screenB599700Rows10752_11264 : List CellEndpoint := screenB599700Rows10752_11008++screenB599700Rows11008_11264
theorem screenB599700Block10752_11264 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10752 screenB599700Boundary11264 screenB599700Rows10752_11264 :=
  screenB599700Block10752_11008.append screenB599700Block11008_11264

def screenB599700Rows10240_11264 : List CellEndpoint := screenB599700Rows10240_10752++screenB599700Rows10752_11264
theorem screenB599700Block10240_11264 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10240 screenB599700Boundary11264 screenB599700Rows10240_11264 :=
  screenB599700Block10240_10752.append screenB599700Block10752_11264

end V8.RealModel.ScreenGrid
