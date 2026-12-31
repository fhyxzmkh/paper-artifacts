import V8Math.ScreenA606900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA606900Rows10240_10272 : List CellEndpoint := [
  ⟨3757269,4025089⟩,
  ⟨3757219,4025043⟩,
  ⟨3757170,4024997⟩,
  ⟨3757120,4024952⟩,
  ⟨3757071,4024906⟩,
  ⟨3757021,4024860⟩,
  ⟨3756972,4024814⟩,
  ⟨3756922,4024768⟩,
  ⟨3756873,4024722⟩,
  ⟨3756823,4024676⟩,
  ⟨3756773,4024630⟩,
  ⟨3756724,4024584⟩,
  ⟨3756674,4024538⟩,
  ⟨3756625,4024492⟩,
  ⟨3756575,4024446⟩,
  ⟨3756526,4024400⟩,
  ⟨3756476,4024355⟩,
  ⟨3756427,4024309⟩,
  ⟨3756377,4024263⟩,
  ⟨3756328,4024217⟩,
  ⟨3756278,4024171⟩,
  ⟨3756229,4024125⟩,
  ⟨3756179,4024079⟩,
  ⟨3756130,4024033⟩,
  ⟨3756080,4023987⟩,
  ⟨3756031,4023942⟩,
  ⟨3755982,4023896⟩,
  ⟨3755932,4023850⟩,
  ⟨3755883,4023804⟩,
  ⟨3755833,4023758⟩,
  ⟨3755784,4023712⟩,
  ⟨3755734,4023667⟩
]

theorem screenA606900Block10240_10272 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10240 screenA606900Boundary10272 screenA606900Rows10240_10272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 10240 screenA606900Rows10240_10272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows10272_10304 : List CellEndpoint := [
  ⟨3755685,4023621⟩,
  ⟨3755635,4023575⟩,
  ⟨3755586,4023529⟩,
  ⟨3755536,4023483⟩,
  ⟨3755487,4023437⟩,
  ⟨3755438,4023392⟩,
  ⟨3755388,4023346⟩,
  ⟨3755339,4023300⟩,
  ⟨3755289,4023254⟩,
  ⟨3755240,4023208⟩,
  ⟨3755191,4023163⟩,
  ⟨3755141,4023117⟩,
  ⟨3755092,4023071⟩,
  ⟨3755042,4023025⟩,
  ⟨3754993,4022979⟩,
  ⟨3754944,4022934⟩,
  ⟨3754894,4022888⟩,
  ⟨3754845,4022842⟩,
  ⟨3754795,4022796⟩,
  ⟨3754746,4022751⟩,
  ⟨3754697,4022705⟩,
  ⟨3754647,4022659⟩,
  ⟨3754598,4022613⟩,
  ⟨3754549,4022568⟩,
  ⟨3754499,4022522⟩,
  ⟨3754450,4022476⟩,
  ⟨3754400,4022430⟩,
  ⟨3754351,4022385⟩,
  ⟨3754302,4022339⟩,
  ⟨3754252,4022293⟩,
  ⟨3754203,4022247⟩,
  ⟨3754154,4022202⟩
]

theorem screenA606900Block10272_10304 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10272 screenA606900Boundary10304 screenA606900Rows10272_10304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 10272 screenA606900Rows10272_10304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows10304_10336 : List CellEndpoint := [
  ⟨3754104,4022156⟩,
  ⟨3754055,4022110⟩,
  ⟨3754006,4022065⟩,
  ⟨3753956,4022019⟩,
  ⟨3753907,4021973⟩,
  ⟨3753858,4021928⟩,
  ⟨3753809,4021882⟩,
  ⟨3753759,4021836⟩,
  ⟨3753710,4021791⟩,
  ⟨3753661,4021745⟩,
  ⟨3753611,4021699⟩,
  ⟨3753562,4021654⟩,
  ⟨3753513,4021608⟩,
  ⟨3753463,4021562⟩,
  ⟨3753414,4021517⟩,
  ⟨3753365,4021471⟩,
  ⟨3753316,4021425⟩,
  ⟨3753266,4021380⟩,
  ⟨3753217,4021334⟩,
  ⟨3753168,4021288⟩,
  ⟨3753119,4021243⟩,
  ⟨3753069,4021197⟩,
  ⟨3753020,4021151⟩,
  ⟨3752971,4021106⟩,
  ⟨3752922,4021060⟩,
  ⟨3752872,4021015⟩,
  ⟨3752823,4020969⟩,
  ⟨3752774,4020923⟩,
  ⟨3752725,4020878⟩,
  ⟨3752676,4020832⟩,
  ⟨3752626,4020787⟩,
  ⟨3752577,4020741⟩
]

theorem screenA606900Block10304_10336 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10304 screenA606900Boundary10336 screenA606900Rows10304_10336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 10304 screenA606900Rows10304_10336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows10336_10368 : List CellEndpoint := [
  ⟨3752528,4020696⟩,
  ⟨3752479,4020650⟩,
  ⟨3752430,4020604⟩,
  ⟨3752380,4020559⟩,
  ⟨3752331,4020513⟩,
  ⟨3752282,4020468⟩,
  ⟨3752233,4020422⟩,
  ⟨3752184,4020377⟩,
  ⟨3752134,4020331⟩,
  ⟨3752085,4020285⟩,
  ⟨3752036,4020240⟩,
  ⟨3751987,4020194⟩,
  ⟨3751938,4020149⟩,
  ⟨3751889,4020103⟩,
  ⟨3751839,4020058⟩,
  ⟨3751790,4020012⟩,
  ⟨3751741,4019967⟩,
  ⟨3751692,4019921⟩,
  ⟨3751643,4019876⟩,
  ⟨3751594,4019830⟩,
  ⟨3751545,4019785⟩,
  ⟨3751496,4019739⟩,
  ⟨3751446,4019694⟩,
  ⟨3751397,4019648⟩,
  ⟨3751348,4019603⟩,
  ⟨3751299,4019557⟩,
  ⟨3751250,4019512⟩,
  ⟨3751201,4019466⟩,
  ⟨3751152,4019421⟩,
  ⟨3751103,4019375⟩,
  ⟨3751054,4019330⟩,
  ⟨3751005,4019284⟩
]

theorem screenA606900Block10336_10368 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10336 screenA606900Boundary10368 screenA606900Rows10336_10368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 10336 screenA606900Rows10336_10368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows10368_10400 : List CellEndpoint := [
  ⟨3750956,4019239⟩,
  ⟨3750906,4019194⟩,
  ⟨3750857,4019148⟩,
  ⟨3750808,4019103⟩,
  ⟨3750759,4019057⟩,
  ⟨3750710,4019012⟩,
  ⟨3750661,4018966⟩,
  ⟨3750612,4018921⟩,
  ⟨3750563,4018875⟩,
  ⟨3750514,4018830⟩,
  ⟨3750465,4018785⟩,
  ⟨3750416,4018739⟩,
  ⟨3750367,4018694⟩,
  ⟨3750318,4018648⟩,
  ⟨3750269,4018603⟩,
  ⟨3750220,4018558⟩,
  ⟨3750171,4018512⟩,
  ⟨3750122,4018467⟩,
  ⟨3750073,4018421⟩,
  ⟨3750024,4018376⟩,
  ⟨3749975,4018331⟩,
  ⟨3749926,4018285⟩,
  ⟨3749877,4018240⟩,
  ⟨3749828,4018195⟩,
  ⟨3749779,4018149⟩,
  ⟨3749730,4018104⟩,
  ⟨3749681,4018059⟩,
  ⟨3749632,4018013⟩,
  ⟨3749583,4017968⟩,
  ⟨3749534,4017922⟩,
  ⟨3749485,4017877⟩,
  ⟨3749436,4017832⟩
]

theorem screenA606900Block10368_10400 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10368 screenA606900Boundary10400 screenA606900Rows10368_10400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 10368 screenA606900Rows10368_10400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows10400_10432 : List CellEndpoint := [
  ⟨3749387,4017786⟩,
  ⟨3749338,4017741⟩,
  ⟨3749290,4017696⟩,
  ⟨3749241,4017651⟩,
  ⟨3749192,4017605⟩,
  ⟨3749143,4017560⟩,
  ⟨3749094,4017515⟩,
  ⟨3749045,4017469⟩,
  ⟨3748996,4017424⟩,
  ⟨3748947,4017379⟩,
  ⟨3748898,4017333⟩,
  ⟨3748849,4017288⟩,
  ⟨3748800,4017243⟩,
  ⟨3748751,4017198⟩,
  ⟨3748702,4017152⟩,
  ⟨3748654,4017107⟩,
  ⟨3748605,4017062⟩,
  ⟨3748556,4017016⟩,
  ⟨3748507,4016971⟩,
  ⟨3748458,4016926⟩,
  ⟨3748409,4016881⟩,
  ⟨3748360,4016835⟩,
  ⟨3748311,4016790⟩,
  ⟨3748263,4016745⟩,
  ⟨3748214,4016700⟩,
  ⟨3748165,4016655⟩,
  ⟨3748116,4016609⟩,
  ⟨3748067,4016564⟩,
  ⟨3748018,4016519⟩,
  ⟨3747969,4016474⟩,
  ⟨3747921,4016428⟩,
  ⟨3747872,4016383⟩
]

theorem screenA606900Block10400_10432 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10400 screenA606900Boundary10432 screenA606900Rows10400_10432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 10400 screenA606900Rows10400_10432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows10432_10464 : List CellEndpoint := [
  ⟨3747823,4016338⟩,
  ⟨3747774,4016293⟩,
  ⟨3747725,4016248⟩,
  ⟨3747676,4016202⟩,
  ⟨3747628,4016157⟩,
  ⟨3747579,4016112⟩,
  ⟨3747530,4016067⟩,
  ⟨3747481,4016022⟩,
  ⟨3747432,4015976⟩,
  ⟨3747384,4015931⟩,
  ⟨3747335,4015886⟩,
  ⟨3747286,4015841⟩,
  ⟨3747237,4015796⟩,
  ⟨3747188,4015751⟩,
  ⟨3747140,4015706⟩,
  ⟨3747091,4015660⟩,
  ⟨3747042,4015615⟩,
  ⟨3746993,4015570⟩,
  ⟨3746945,4015525⟩,
  ⟨3746896,4015480⟩,
  ⟨3746847,4015435⟩,
  ⟨3746798,4015390⟩,
  ⟨3746750,4015344⟩,
  ⟨3746701,4015299⟩,
  ⟨3746652,4015254⟩,
  ⟨3746603,4015209⟩,
  ⟨3746555,4015164⟩,
  ⟨3746506,4015119⟩,
  ⟨3746457,4015074⟩,
  ⟨3746408,4015029⟩,
  ⟨3746360,4014984⟩,
  ⟨3746311,4014939⟩
]

theorem screenA606900Block10432_10464 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10432 screenA606900Boundary10464 screenA606900Rows10432_10464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 10432 screenA606900Rows10432_10464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows10464_10496 : List CellEndpoint := [
  ⟨3746262,4014893⟩,
  ⟨3746214,4014848⟩,
  ⟨3746165,4014803⟩,
  ⟨3746116,4014758⟩,
  ⟨3746068,4014713⟩,
  ⟨3746019,4014668⟩,
  ⟨3745970,4014623⟩,
  ⟨3745921,4014578⟩,
  ⟨3745873,4014533⟩,
  ⟨3745824,4014488⟩,
  ⟨3745775,4014443⟩,
  ⟨3745727,4014398⟩,
  ⟨3745678,4014353⟩,
  ⟨3745629,4014308⟩,
  ⟨3745581,4014263⟩,
  ⟨3745532,4014218⟩,
  ⟨3745484,4014173⟩,
  ⟨3745435,4014128⟩,
  ⟨3745386,4014083⟩,
  ⟨3745338,4014038⟩,
  ⟨3745289,4013993⟩,
  ⟨3745240,4013948⟩,
  ⟨3745192,4013903⟩,
  ⟨3745143,4013858⟩,
  ⟨3745094,4013813⟩,
  ⟨3745046,4013768⟩,
  ⟨3744997,4013723⟩,
  ⟨3744949,4013678⟩,
  ⟨3744900,4013633⟩,
  ⟨3744851,4013588⟩,
  ⟨3744803,4013543⟩,
  ⟨3744754,4013498⟩
]

theorem screenA606900Block10464_10496 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10464 screenA606900Boundary10496 screenA606900Rows10464_10496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 10464 screenA606900Rows10464_10496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows10496_10528 : List CellEndpoint := [
  ⟨3744706,4013453⟩,
  ⟨3744657,4013408⟩,
  ⟨3744609,4013363⟩,
  ⟨3744560,4013318⟩,
  ⟨3744511,4013273⟩,
  ⟨3744463,4013228⟩,
  ⟨3744414,4013183⟩,
  ⟨3744366,4013138⟩,
  ⟨3744317,4013093⟩,
  ⟨3744269,4013048⟩,
  ⟨3744220,4013003⟩,
  ⟨3744172,4012959⟩,
  ⟨3744123,4012914⟩,
  ⟨3744074,4012869⟩,
  ⟨3744026,4012824⟩,
  ⟨3743977,4012779⟩,
  ⟨3743929,4012734⟩,
  ⟨3743880,4012689⟩,
  ⟨3743832,4012644⟩,
  ⟨3743783,4012599⟩,
  ⟨3743735,4012554⟩,
  ⟨3743686,4012510⟩,
  ⟨3743638,4012465⟩,
  ⟨3743589,4012420⟩,
  ⟨3743541,4012375⟩,
  ⟨3743492,4012330⟩,
  ⟨3743444,4012285⟩,
  ⟨3743395,4012240⟩,
  ⟨3743347,4012196⟩,
  ⟨3743298,4012151⟩,
  ⟨3743250,4012106⟩,
  ⟨3743202,4012061⟩
]

theorem screenA606900Block10496_10528 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10496 screenA606900Boundary10528 screenA606900Rows10496_10528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 10496 screenA606900Rows10496_10528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows10528_10560 : List CellEndpoint := [
  ⟨3743153,4012016⟩,
  ⟨3743105,4011971⟩,
  ⟨3743056,4011927⟩,
  ⟨3743008,4011882⟩,
  ⟨3742959,4011837⟩,
  ⟨3742911,4011792⟩,
  ⟨3742862,4011747⟩,
  ⟨3742814,4011702⟩,
  ⟨3742765,4011658⟩,
  ⟨3742717,4011613⟩,
  ⟨3742669,4011568⟩,
  ⟨3742620,4011523⟩,
  ⟨3742572,4011478⟩,
  ⟨3742523,4011434⟩,
  ⟨3742475,4011389⟩,
  ⟨3742427,4011344⟩,
  ⟨3742378,4011299⟩,
  ⟨3742330,4011255⟩,
  ⟨3742281,4011210⟩,
  ⟨3742233,4011165⟩,
  ⟨3742185,4011120⟩,
  ⟨3742136,4011075⟩,
  ⟨3742088,4011031⟩,
  ⟨3742039,4010986⟩,
  ⟨3741991,4010941⟩,
  ⟨3741943,4010896⟩,
  ⟨3741894,4010852⟩,
  ⟨3741846,4010807⟩,
  ⟨3741798,4010762⟩,
  ⟨3741749,4010718⟩,
  ⟨3741701,4010673⟩,
  ⟨3741652,4010628⟩
]

theorem screenA606900Block10528_10560 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10528 screenA606900Boundary10560 screenA606900Rows10528_10560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 10528 screenA606900Rows10528_10560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows10560_10592 : List CellEndpoint := [
  ⟨3741604,4010583⟩,
  ⟨3741556,4010539⟩,
  ⟨3741507,4010494⟩,
  ⟨3741459,4010449⟩,
  ⟨3741411,4010405⟩,
  ⟨3741362,4010360⟩,
  ⟨3741314,4010315⟩,
  ⟨3741266,4010270⟩,
  ⟨3741217,4010226⟩,
  ⟨3741169,4010181⟩,
  ⟨3741121,4010136⟩,
  ⟨3741073,4010092⟩,
  ⟨3741024,4010047⟩,
  ⟨3740976,4010002⟩,
  ⟨3740928,4009958⟩,
  ⟨3740879,4009913⟩,
  ⟨3740831,4009868⟩,
  ⟨3740783,4009824⟩,
  ⟨3740734,4009779⟩,
  ⟨3740686,4009735⟩,
  ⟨3740638,4009690⟩,
  ⟨3740590,4009645⟩,
  ⟨3740541,4009601⟩,
  ⟨3740493,4009556⟩,
  ⟨3740445,4009511⟩,
  ⟨3740397,4009467⟩,
  ⟨3740348,4009422⟩,
  ⟨3740300,4009377⟩,
  ⟨3740252,4009333⟩,
  ⟨3740204,4009288⟩,
  ⟨3740155,4009244⟩,
  ⟨3740107,4009199⟩
]

theorem screenA606900Block10560_10592 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10560 screenA606900Boundary10592 screenA606900Rows10560_10592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 10560 screenA606900Rows10560_10592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows10592_10624 : List CellEndpoint := [
  ⟨3740059,4009154⟩,
  ⟨3740011,4009110⟩,
  ⟨3739963,4009065⟩,
  ⟨3739914,4009021⟩,
  ⟨3739866,4008976⟩,
  ⟨3739818,4008932⟩,
  ⟨3739770,4008887⟩,
  ⟨3739722,4008842⟩,
  ⟨3739673,4008798⟩,
  ⟨3739625,4008753⟩,
  ⟨3739577,4008709⟩,
  ⟨3739529,4008664⟩,
  ⟨3739481,4008620⟩,
  ⟨3739432,4008575⟩,
  ⟨3739384,4008531⟩,
  ⟨3739336,4008486⟩,
  ⟨3739288,4008441⟩,
  ⟨3739240,4008397⟩,
  ⟨3739192,4008352⟩,
  ⟨3739144,4008308⟩,
  ⟨3739095,4008263⟩,
  ⟨3739047,4008219⟩,
  ⟨3738999,4008174⟩,
  ⟨3738951,4008130⟩,
  ⟨3738903,4008085⟩,
  ⟨3738855,4008041⟩,
  ⟨3738807,4007996⟩,
  ⟨3738758,4007952⟩,
  ⟨3738710,4007907⟩,
  ⟨3738662,4007863⟩,
  ⟨3738614,4007818⟩,
  ⟨3738566,4007774⟩
]

theorem screenA606900Block10592_10624 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10592 screenA606900Boundary10624 screenA606900Rows10592_10624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 10592 screenA606900Rows10592_10624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows10624_10656 : List CellEndpoint := [
  ⟨3738518,4007729⟩,
  ⟨3738470,4007685⟩,
  ⟨3738422,4007640⟩,
  ⟨3738374,4007596⟩,
  ⟨3738326,4007552⟩,
  ⟨3738277,4007507⟩,
  ⟨3738229,4007463⟩,
  ⟨3738181,4007418⟩,
  ⟨3738133,4007374⟩,
  ⟨3738085,4007329⟩,
  ⟨3738037,4007285⟩,
  ⟨3737989,4007240⟩,
  ⟨3737941,4007196⟩,
  ⟨3737893,4007152⟩,
  ⟨3737845,4007107⟩,
  ⟨3737797,4007063⟩,
  ⟨3737749,4007018⟩,
  ⟨3737701,4006974⟩,
  ⟨3737653,4006930⟩,
  ⟨3737605,4006885⟩,
  ⟨3737557,4006841⟩,
  ⟨3737509,4006796⟩,
  ⟨3737460,4006752⟩,
  ⟨3737412,4006708⟩,
  ⟨3737364,4006663⟩,
  ⟨3737316,4006619⟩,
  ⟨3737268,4006574⟩,
  ⟨3737220,4006530⟩,
  ⟨3737172,4006486⟩,
  ⟨3737124,4006441⟩,
  ⟨3737076,4006397⟩,
  ⟨3737028,4006353⟩
]

theorem screenA606900Block10624_10656 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10624 screenA606900Boundary10656 screenA606900Rows10624_10656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 10624 screenA606900Rows10624_10656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows10656_10688 : List CellEndpoint := [
  ⟨3736980,4006308⟩,
  ⟨3736932,4006264⟩,
  ⟨3736884,4006219⟩,
  ⟨3736836,4006175⟩,
  ⟨3736788,4006131⟩,
  ⟨3736740,4006086⟩,
  ⟨3736692,4006042⟩,
  ⟨3736645,4005998⟩,
  ⟨3736597,4005953⟩,
  ⟨3736549,4005909⟩,
  ⟨3736501,4005865⟩,
  ⟨3736453,4005821⟩,
  ⟨3736405,4005776⟩,
  ⟨3736357,4005732⟩,
  ⟨3736309,4005688⟩,
  ⟨3736261,4005643⟩,
  ⟨3736213,4005599⟩,
  ⟨3736165,4005555⟩,
  ⟨3736117,4005510⟩,
  ⟨3736069,4005466⟩,
  ⟨3736021,4005422⟩,
  ⟨3735973,4005378⟩,
  ⟨3735926,4005333⟩,
  ⟨3735878,4005289⟩,
  ⟨3735830,4005245⟩,
  ⟨3735782,4005201⟩,
  ⟨3735734,4005156⟩,
  ⟨3735686,4005112⟩,
  ⟨3735638,4005068⟩,
  ⟨3735590,4005024⟩,
  ⟨3735542,4004979⟩,
  ⟨3735494,4004935⟩
]

theorem screenA606900Block10656_10688 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10656 screenA606900Boundary10688 screenA606900Rows10656_10688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 10656 screenA606900Rows10656_10688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows10688_10720 : List CellEndpoint := [
  ⟨3735447,4004891⟩,
  ⟨3735399,4004847⟩,
  ⟨3735351,4004802⟩,
  ⟨3735303,4004758⟩,
  ⟨3735255,4004714⟩,
  ⟨3735207,4004670⟩,
  ⟨3735159,4004625⟩,
  ⟨3735112,4004581⟩,
  ⟨3735064,4004537⟩,
  ⟨3735016,4004493⟩,
  ⟨3734968,4004449⟩,
  ⟨3734920,4004404⟩,
  ⟨3734872,4004360⟩,
  ⟨3734825,4004316⟩,
  ⟨3734777,4004272⟩,
  ⟨3734729,4004228⟩,
  ⟨3734681,4004183⟩,
  ⟨3734633,4004139⟩,
  ⟨3734585,4004095⟩,
  ⟨3734538,4004051⟩,
  ⟨3734490,4004007⟩,
  ⟨3734442,4003963⟩,
  ⟨3734394,4003919⟩,
  ⟨3734346,4003874⟩,
  ⟨3734299,4003830⟩,
  ⟨3734251,4003786⟩,
  ⟨3734203,4003742⟩,
  ⟨3734155,4003698⟩,
  ⟨3734108,4003654⟩,
  ⟨3734060,4003610⟩,
  ⟨3734012,4003565⟩,
  ⟨3733964,4003521⟩
]

theorem screenA606900Block10688_10720 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10688 screenA606900Boundary10720 screenA606900Rows10688_10720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 10688 screenA606900Rows10688_10720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows10720_10752 : List CellEndpoint := [
  ⟨3733917,4003477⟩,
  ⟨3733869,4003433⟩,
  ⟨3733821,4003389⟩,
  ⟨3733773,4003345⟩,
  ⟨3733726,4003301⟩,
  ⟨3733678,4003257⟩,
  ⟨3733630,4003213⟩,
  ⟨3733582,4003168⟩,
  ⟨3733535,4003124⟩,
  ⟨3733487,4003080⟩,
  ⟨3733439,4003036⟩,
  ⟨3733392,4002992⟩,
  ⟨3733344,4002948⟩,
  ⟨3733296,4002904⟩,
  ⟨3733248,4002860⟩,
  ⟨3733201,4002816⟩,
  ⟨3733153,4002772⟩,
  ⟨3733105,4002728⟩,
  ⟨3733058,4002684⟩,
  ⟨3733010,4002640⟩,
  ⟨3732962,4002596⟩,
  ⟨3732915,4002552⟩,
  ⟨3732867,4002507⟩,
  ⟨3732819,4002463⟩,
  ⟨3732772,4002419⟩,
  ⟨3732724,4002375⟩,
  ⟨3732676,4002331⟩,
  ⟨3732629,4002287⟩,
  ⟨3732581,4002243⟩,
  ⟨3732533,4002199⟩,
  ⟨3732486,4002155⟩,
  ⟨3732438,4002111⟩
]

theorem screenA606900Block10720_10752 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10720 screenA606900Boundary10752 screenA606900Rows10720_10752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 10720 screenA606900Rows10720_10752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows10240_10304 : List CellEndpoint := screenA606900Rows10240_10272++screenA606900Rows10272_10304
theorem screenA606900Block10240_10304 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10240 screenA606900Boundary10304 screenA606900Rows10240_10304 :=
  screenA606900Block10240_10272.append screenA606900Block10272_10304

def screenA606900Rows10304_10368 : List CellEndpoint := screenA606900Rows10304_10336++screenA606900Rows10336_10368
theorem screenA606900Block10304_10368 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10304 screenA606900Boundary10368 screenA606900Rows10304_10368 :=
  screenA606900Block10304_10336.append screenA606900Block10336_10368

def screenA606900Rows10240_10368 : List CellEndpoint := screenA606900Rows10240_10304++screenA606900Rows10304_10368
theorem screenA606900Block10240_10368 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10240 screenA606900Boundary10368 screenA606900Rows10240_10368 :=
  screenA606900Block10240_10304.append screenA606900Block10304_10368

def screenA606900Rows10368_10432 : List CellEndpoint := screenA606900Rows10368_10400++screenA606900Rows10400_10432
theorem screenA606900Block10368_10432 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10368 screenA606900Boundary10432 screenA606900Rows10368_10432 :=
  screenA606900Block10368_10400.append screenA606900Block10400_10432

def screenA606900Rows10432_10496 : List CellEndpoint := screenA606900Rows10432_10464++screenA606900Rows10464_10496
theorem screenA606900Block10432_10496 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10432 screenA606900Boundary10496 screenA606900Rows10432_10496 :=
  screenA606900Block10432_10464.append screenA606900Block10464_10496

def screenA606900Rows10368_10496 : List CellEndpoint := screenA606900Rows10368_10432++screenA606900Rows10432_10496
theorem screenA606900Block10368_10496 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10368 screenA606900Boundary10496 screenA606900Rows10368_10496 :=
  screenA606900Block10368_10432.append screenA606900Block10432_10496

def screenA606900Rows10240_10496 : List CellEndpoint := screenA606900Rows10240_10368++screenA606900Rows10368_10496
theorem screenA606900Block10240_10496 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10240 screenA606900Boundary10496 screenA606900Rows10240_10496 :=
  screenA606900Block10240_10368.append screenA606900Block10368_10496

def screenA606900Rows10496_10560 : List CellEndpoint := screenA606900Rows10496_10528++screenA606900Rows10528_10560
theorem screenA606900Block10496_10560 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10496 screenA606900Boundary10560 screenA606900Rows10496_10560 :=
  screenA606900Block10496_10528.append screenA606900Block10528_10560

def screenA606900Rows10560_10624 : List CellEndpoint := screenA606900Rows10560_10592++screenA606900Rows10592_10624
theorem screenA606900Block10560_10624 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10560 screenA606900Boundary10624 screenA606900Rows10560_10624 :=
  screenA606900Block10560_10592.append screenA606900Block10592_10624

def screenA606900Rows10496_10624 : List CellEndpoint := screenA606900Rows10496_10560++screenA606900Rows10560_10624
theorem screenA606900Block10496_10624 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10496 screenA606900Boundary10624 screenA606900Rows10496_10624 :=
  screenA606900Block10496_10560.append screenA606900Block10560_10624

def screenA606900Rows10624_10688 : List CellEndpoint := screenA606900Rows10624_10656++screenA606900Rows10656_10688
theorem screenA606900Block10624_10688 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10624 screenA606900Boundary10688 screenA606900Rows10624_10688 :=
  screenA606900Block10624_10656.append screenA606900Block10656_10688

def screenA606900Rows10688_10752 : List CellEndpoint := screenA606900Rows10688_10720++screenA606900Rows10720_10752
theorem screenA606900Block10688_10752 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10688 screenA606900Boundary10752 screenA606900Rows10688_10752 :=
  screenA606900Block10688_10720.append screenA606900Block10720_10752

def screenA606900Rows10624_10752 : List CellEndpoint := screenA606900Rows10624_10688++screenA606900Rows10688_10752
theorem screenA606900Block10624_10752 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10624 screenA606900Boundary10752 screenA606900Rows10624_10752 :=
  screenA606900Block10624_10688.append screenA606900Block10688_10752

def screenA606900Rows10496_10752 : List CellEndpoint := screenA606900Rows10496_10624++screenA606900Rows10624_10752
theorem screenA606900Block10496_10752 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10496 screenA606900Boundary10752 screenA606900Rows10496_10752 :=
  screenA606900Block10496_10624.append screenA606900Block10624_10752

def screenA606900Rows10240_10752 : List CellEndpoint := screenA606900Rows10240_10496++screenA606900Rows10496_10752
theorem screenA606900Block10240_10752 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10240 screenA606900Boundary10752 screenA606900Rows10240_10752 :=
  screenA606900Block10240_10496.append screenA606900Block10496_10752

end V8.RealModel.ScreenGrid
