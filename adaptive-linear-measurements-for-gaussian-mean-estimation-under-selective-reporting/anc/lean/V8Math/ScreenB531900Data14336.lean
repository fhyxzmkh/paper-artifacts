import V8Math.ScreenB531900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridScaledChecks

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB531900Rows14336_14368 : List CellEndpoint := [
  ⟨3544296,3831162⟩,
  ⟨3544257,3831127⟩,
  ⟨3544219,3831093⟩,
  ⟨3544180,3831059⟩,
  ⟨3544142,3831024⟩,
  ⟨3544104,3830990⟩,
  ⟨3544065,3830956⟩,
  ⟨3544027,3830922⟩,
  ⟨3543988,3830887⟩,
  ⟨3543950,3830853⟩,
  ⟨3543911,3830819⟩,
  ⟨3543873,3830784⟩,
  ⟨3543835,3830750⟩,
  ⟨3543796,3830716⟩,
  ⟨3543758,3830681⟩,
  ⟨3543719,3830647⟩,
  ⟨3543681,3830613⟩,
  ⟨3543643,3830579⟩,
  ⟨3543604,3830544⟩,
  ⟨3543566,3830510⟩,
  ⟨3543527,3830476⟩,
  ⟨3543489,3830441⟩,
  ⟨3543451,3830407⟩,
  ⟨3543412,3830373⟩,
  ⟨3543374,3830339⟩,
  ⟨3543335,3830304⟩,
  ⟨3543297,3830270⟩,
  ⟨3543259,3830236⟩,
  ⟨3543220,3830202⟩,
  ⟨3543182,3830167⟩,
  ⟨3543144,3830133⟩,
  ⟨3543105,3830099⟩
]

theorem screenB531900Block14336_14368 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14336 screenB531900Boundary14368 screenB531900Rows14336_14368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 14336 screenB531900Rows14336_14368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows14368_14400 : List CellEndpoint := [
  ⟨3543067,3830065⟩,
  ⟨3543028,3830030⟩,
  ⟨3542990,3829996⟩,
  ⟨3542952,3829962⟩,
  ⟨3542913,3829928⟩,
  ⟨3542875,3829893⟩,
  ⟨3542837,3829859⟩,
  ⟨3542798,3829825⟩,
  ⟨3542760,3829791⟩,
  ⟨3542721,3829756⟩,
  ⟨3542683,3829722⟩,
  ⟨3542645,3829688⟩,
  ⟨3542606,3829654⟩,
  ⟨3542568,3829619⟩,
  ⟨3542530,3829585⟩,
  ⟨3542491,3829551⟩,
  ⟨3542453,3829517⟩,
  ⟨3542415,3829483⟩,
  ⟨3542376,3829448⟩,
  ⟨3542338,3829414⟩,
  ⟨3542300,3829380⟩,
  ⟨3542261,3829346⟩,
  ⟨3542223,3829312⟩,
  ⟨3542185,3829277⟩,
  ⟨3542146,3829243⟩,
  ⟨3542108,3829209⟩,
  ⟨3542070,3829175⟩,
  ⟨3542031,3829141⟩,
  ⟨3541993,3829106⟩,
  ⟨3541955,3829072⟩,
  ⟨3541916,3829038⟩,
  ⟨3541878,3829004⟩
]

theorem screenB531900Block14368_14400 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14368 screenB531900Boundary14400 screenB531900Rows14368_14400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 14368 screenB531900Rows14368_14400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows14400_14432 : List CellEndpoint := [
  ⟨3541840,3828970⟩,
  ⟨3541802,3828935⟩,
  ⟨3541763,3828901⟩,
  ⟨3541725,3828867⟩,
  ⟨3541687,3828833⟩,
  ⟨3541648,3828799⟩,
  ⟨3541610,3828765⟩,
  ⟨3541572,3828730⟩,
  ⟨3541533,3828696⟩,
  ⟨3541495,3828662⟩,
  ⟨3541457,3828628⟩,
  ⟨3541419,3828594⟩,
  ⟨3541380,3828560⟩,
  ⟨3541342,3828525⟩,
  ⟨3541304,3828491⟩,
  ⟨3541265,3828457⟩,
  ⟨3541227,3828423⟩,
  ⟨3541189,3828389⟩,
  ⟨3541151,3828355⟩,
  ⟨3541112,3828320⟩,
  ⟨3541074,3828286⟩,
  ⟨3541036,3828252⟩,
  ⟨3540998,3828218⟩,
  ⟨3540959,3828184⟩,
  ⟨3540921,3828150⟩,
  ⟨3540883,3828116⟩,
  ⟨3540845,3828081⟩,
  ⟨3540806,3828047⟩,
  ⟨3540768,3828013⟩,
  ⟨3540730,3827979⟩,
  ⟨3540691,3827945⟩,
  ⟨3540653,3827911⟩
]

theorem screenB531900Block14400_14432 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14400 screenB531900Boundary14432 screenB531900Rows14400_14432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 14400 screenB531900Rows14400_14432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows14432_14464 : List CellEndpoint := [
  ⟨3540615,3827877⟩,
  ⟨3540577,3827843⟩,
  ⟨3540538,3827808⟩,
  ⟨3540500,3827774⟩,
  ⟨3540462,3827740⟩,
  ⟨3540424,3827706⟩,
  ⟨3540386,3827672⟩,
  ⟨3540347,3827638⟩,
  ⟨3540309,3827604⟩,
  ⟨3540271,3827570⟩,
  ⟨3540233,3827536⟩,
  ⟨3540194,3827502⟩,
  ⟨3540156,3827467⟩,
  ⟨3540118,3827433⟩,
  ⟨3540080,3827399⟩,
  ⟨3540041,3827365⟩,
  ⟨3540003,3827331⟩,
  ⟨3539965,3827297⟩,
  ⟨3539927,3827263⟩,
  ⟨3539889,3827229⟩,
  ⟨3539850,3827195⟩,
  ⟨3539812,3827161⟩,
  ⟨3539774,3827127⟩,
  ⟨3539736,3827093⟩,
  ⟨3539698,3827058⟩,
  ⟨3539659,3827024⟩,
  ⟨3539621,3826990⟩,
  ⟨3539583,3826956⟩,
  ⟨3539545,3826922⟩,
  ⟨3539507,3826888⟩,
  ⟨3539468,3826854⟩,
  ⟨3539430,3826820⟩
]

theorem screenB531900Block14432_14464 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14432 screenB531900Boundary14464 screenB531900Rows14432_14464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 14432 screenB531900Rows14432_14464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows14464_14496 : List CellEndpoint := [
  ⟨3539392,3826786⟩,
  ⟨3539354,3826752⟩,
  ⟨3539316,3826718⟩,
  ⟨3539278,3826684⟩,
  ⟨3539239,3826650⟩,
  ⟨3539201,3826616⟩,
  ⟨3539163,3826582⟩,
  ⟨3539125,3826548⟩,
  ⟨3539087,3826514⟩,
  ⟨3539049,3826480⟩,
  ⟨3539010,3826446⟩,
  ⟨3538972,3826412⟩,
  ⟨3538934,3826378⟩,
  ⟨3538896,3826344⟩,
  ⟨3538858,3826310⟩,
  ⟨3538820,3826275⟩,
  ⟨3538781,3826241⟩,
  ⟨3538743,3826207⟩,
  ⟨3538705,3826173⟩,
  ⟨3538667,3826139⟩,
  ⟨3538629,3826105⟩,
  ⟨3538591,3826071⟩,
  ⟨3538553,3826037⟩,
  ⟨3538515,3826003⟩,
  ⟨3538476,3825969⟩,
  ⟨3538438,3825935⟩,
  ⟨3538400,3825901⟩,
  ⟨3538362,3825867⟩,
  ⟨3538324,3825833⟩,
  ⟨3538286,3825799⟩,
  ⟨3538248,3825765⟩,
  ⟨3538210,3825731⟩
]

theorem screenB531900Block14464_14496 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14464 screenB531900Boundary14496 screenB531900Rows14464_14496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 14464 screenB531900Rows14464_14496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows14496_14528 : List CellEndpoint := [
  ⟨3538171,3825697⟩,
  ⟨3538133,3825663⟩,
  ⟨3538095,3825629⟩,
  ⟨3538057,3825595⟩,
  ⟨3538019,3825562⟩,
  ⟨3537981,3825528⟩,
  ⟨3537943,3825494⟩,
  ⟨3537905,3825460⟩,
  ⟨3537867,3825426⟩,
  ⟨3537828,3825392⟩,
  ⟨3537790,3825358⟩,
  ⟨3537752,3825324⟩,
  ⟨3537714,3825290⟩,
  ⟨3537676,3825256⟩,
  ⟨3537638,3825222⟩,
  ⟨3537600,3825188⟩,
  ⟨3537562,3825154⟩,
  ⟨3537524,3825120⟩,
  ⟨3537486,3825086⟩,
  ⟨3537448,3825052⟩,
  ⟨3537410,3825018⟩,
  ⟨3537372,3824984⟩,
  ⟨3537333,3824950⟩,
  ⟨3537295,3824916⟩,
  ⟨3537257,3824882⟩,
  ⟨3537219,3824848⟩,
  ⟨3537181,3824815⟩,
  ⟨3537143,3824781⟩,
  ⟨3537105,3824747⟩,
  ⟨3537067,3824713⟩,
  ⟨3537029,3824679⟩,
  ⟨3536991,3824645⟩
]

theorem screenB531900Block14496_14528 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14496 screenB531900Boundary14528 screenB531900Rows14496_14528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 14496 screenB531900Rows14496_14528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows14528_14560 : List CellEndpoint := [
  ⟨3536953,3824611⟩,
  ⟨3536915,3824577⟩,
  ⟨3536877,3824543⟩,
  ⟨3536839,3824509⟩,
  ⟨3536801,3824475⟩,
  ⟨3536763,3824441⟩,
  ⟨3536725,3824408⟩,
  ⟨3536687,3824374⟩,
  ⟨3536649,3824340⟩,
  ⟨3536611,3824306⟩,
  ⟨3536573,3824272⟩,
  ⟨3536535,3824238⟩,
  ⟨3536497,3824204⟩,
  ⟨3536459,3824170⟩,
  ⟨3536420,3824136⟩,
  ⟨3536382,3824102⟩,
  ⟨3536344,3824069⟩,
  ⟨3536306,3824035⟩,
  ⟨3536268,3824001⟩,
  ⟨3536230,3823967⟩,
  ⟨3536192,3823933⟩,
  ⟨3536154,3823899⟩,
  ⟨3536116,3823865⟩,
  ⟨3536078,3823831⟩,
  ⟨3536040,3823798⟩,
  ⟨3536002,3823764⟩,
  ⟨3535964,3823730⟩,
  ⟨3535926,3823696⟩,
  ⟨3535888,3823662⟩,
  ⟨3535850,3823628⟩,
  ⟨3535813,3823594⟩,
  ⟨3535775,3823560⟩
]

theorem screenB531900Block14528_14560 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14528 screenB531900Boundary14560 screenB531900Rows14528_14560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 14528 screenB531900Rows14528_14560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows14560_14592 : List CellEndpoint := [
  ⟨3535737,3823527⟩,
  ⟨3535699,3823493⟩,
  ⟨3535661,3823459⟩,
  ⟨3535623,3823425⟩,
  ⟨3535585,3823391⟩,
  ⟨3535547,3823357⟩,
  ⟨3535509,3823324⟩,
  ⟨3535471,3823290⟩,
  ⟨3535433,3823256⟩,
  ⟨3535395,3823222⟩,
  ⟨3535357,3823188⟩,
  ⟨3535319,3823154⟩,
  ⟨3535281,3823121⟩,
  ⟨3535243,3823087⟩,
  ⟨3535205,3823053⟩,
  ⟨3535167,3823019⟩,
  ⟨3535129,3822985⟩,
  ⟨3535091,3822951⟩,
  ⟨3535053,3822918⟩,
  ⟨3535015,3822884⟩,
  ⟨3534977,3822850⟩,
  ⟨3534939,3822816⟩,
  ⟨3534901,3822782⟩,
  ⟨3534863,3822749⟩,
  ⟨3534826,3822715⟩,
  ⟨3534788,3822681⟩,
  ⟨3534750,3822647⟩,
  ⟨3534712,3822613⟩,
  ⟨3534674,3822580⟩,
  ⟨3534636,3822546⟩,
  ⟨3534598,3822512⟩,
  ⟨3534560,3822478⟩
]

theorem screenB531900Block14560_14592 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14560 screenB531900Boundary14592 screenB531900Rows14560_14592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 14560 screenB531900Rows14560_14592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows14592_14624 : List CellEndpoint := [
  ⟨3534522,3822444⟩,
  ⟨3534484,3822411⟩,
  ⟨3534446,3822377⟩,
  ⟨3534408,3822343⟩,
  ⟨3534370,3822309⟩,
  ⟨3534333,3822275⟩,
  ⟨3534295,3822242⟩,
  ⟨3534257,3822208⟩,
  ⟨3534219,3822174⟩,
  ⟨3534181,3822140⟩,
  ⟨3534143,3822107⟩,
  ⟨3534105,3822073⟩,
  ⟨3534067,3822039⟩,
  ⟨3534029,3822005⟩,
  ⟨3533991,3821972⟩,
  ⟨3533954,3821938⟩,
  ⟨3533916,3821904⟩,
  ⟨3533878,3821870⟩,
  ⟨3533840,3821837⟩,
  ⟨3533802,3821803⟩,
  ⟨3533764,3821769⟩,
  ⟨3533726,3821735⟩,
  ⟨3533688,3821702⟩,
  ⟨3533650,3821668⟩,
  ⟨3533613,3821634⟩,
  ⟨3533575,3821600⟩,
  ⟨3533537,3821567⟩,
  ⟨3533499,3821533⟩,
  ⟨3533461,3821499⟩,
  ⟨3533423,3821465⟩,
  ⟨3533385,3821432⟩,
  ⟨3533348,3821398⟩
]

theorem screenB531900Block14592_14624 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14592 screenB531900Boundary14624 screenB531900Rows14592_14624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 14592 screenB531900Rows14592_14624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows14624_14656 : List CellEndpoint := [
  ⟨3533310,3821364⟩,
  ⟨3533272,3821331⟩,
  ⟨3533234,3821297⟩,
  ⟨3533196,3821263⟩,
  ⟨3533158,3821229⟩,
  ⟨3533120,3821196⟩,
  ⟨3533083,3821162⟩,
  ⟨3533045,3821128⟩,
  ⟨3533007,3821095⟩,
  ⟨3532969,3821061⟩,
  ⟨3532931,3821027⟩,
  ⟨3532893,3820993⟩,
  ⟨3532856,3820960⟩,
  ⟨3532818,3820926⟩,
  ⟨3532780,3820892⟩,
  ⟨3532742,3820859⟩,
  ⟨3532704,3820825⟩,
  ⟨3532666,3820791⟩,
  ⟨3532629,3820758⟩,
  ⟨3532591,3820724⟩,
  ⟨3532553,3820690⟩,
  ⟨3532515,3820657⟩,
  ⟨3532477,3820623⟩,
  ⟨3532440,3820589⟩,
  ⟨3532402,3820556⟩,
  ⟨3532364,3820522⟩,
  ⟨3532326,3820488⟩,
  ⟨3532288,3820455⟩,
  ⟨3532251,3820421⟩,
  ⟨3532213,3820387⟩,
  ⟨3532175,3820354⟩,
  ⟨3532137,3820320⟩
]

theorem screenB531900Block14624_14656 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14624 screenB531900Boundary14656 screenB531900Rows14624_14656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 14624 screenB531900Rows14624_14656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows14656_14688 : List CellEndpoint := [
  ⟨3532099,3820286⟩,
  ⟨3532062,3820253⟩,
  ⟨3532024,3820219⟩,
  ⟨3531986,3820185⟩,
  ⟨3531948,3820152⟩,
  ⟨3531910,3820118⟩,
  ⟨3531873,3820084⟩,
  ⟨3531835,3820051⟩,
  ⟨3531797,3820017⟩,
  ⟨3531759,3819983⟩,
  ⟨3531722,3819950⟩,
  ⟨3531684,3819916⟩,
  ⟨3531646,3819882⟩,
  ⟨3531608,3819849⟩,
  ⟨3531571,3819815⟩,
  ⟨3531533,3819782⟩,
  ⟨3531495,3819748⟩,
  ⟨3531457,3819714⟩,
  ⟨3531419,3819681⟩,
  ⟨3531382,3819647⟩,
  ⟨3531344,3819613⟩,
  ⟨3531306,3819580⟩,
  ⟨3531268,3819546⟩,
  ⟨3531231,3819513⟩,
  ⟨3531193,3819479⟩,
  ⟨3531155,3819445⟩,
  ⟨3531118,3819412⟩,
  ⟨3531080,3819378⟩,
  ⟨3531042,3819345⟩,
  ⟨3531004,3819311⟩,
  ⟨3530967,3819277⟩,
  ⟨3530929,3819244⟩
]

theorem screenB531900Block14656_14688 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14656 screenB531900Boundary14688 screenB531900Rows14656_14688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 14656 screenB531900Rows14656_14688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows14688_14720 : List CellEndpoint := [
  ⟨3530891,3819210⟩,
  ⟨3530853,3819177⟩,
  ⟨3530816,3819143⟩,
  ⟨3530778,3819109⟩,
  ⟨3530740,3819076⟩,
  ⟨3530703,3819042⟩,
  ⟨3530665,3819009⟩,
  ⟨3530627,3818975⟩,
  ⟨3530589,3818942⟩,
  ⟨3530552,3818908⟩,
  ⟨3530514,3818874⟩,
  ⟨3530476,3818841⟩,
  ⟨3530439,3818807⟩,
  ⟨3530401,3818774⟩,
  ⟨3530363,3818740⟩,
  ⟨3530326,3818707⟩,
  ⟨3530288,3818673⟩,
  ⟨3530250,3818639⟩,
  ⟨3530212,3818606⟩,
  ⟨3530175,3818572⟩,
  ⟨3530137,3818539⟩,
  ⟨3530099,3818505⟩,
  ⟨3530062,3818472⟩,
  ⟨3530024,3818438⟩,
  ⟨3529986,3818405⟩,
  ⟨3529949,3818371⟩,
  ⟨3529911,3818338⟩,
  ⟨3529873,3818304⟩,
  ⟨3529836,3818270⟩,
  ⟨3529798,3818237⟩,
  ⟨3529760,3818203⟩,
  ⟨3529723,3818170⟩
]

theorem screenB531900Block14688_14720 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14688 screenB531900Boundary14720 screenB531900Rows14688_14720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 14688 screenB531900Rows14688_14720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows14720_14752 : List CellEndpoint := [
  ⟨3529685,3818136⟩,
  ⟨3529647,3818103⟩,
  ⟨3529610,3818069⟩,
  ⟨3529572,3818036⟩,
  ⟨3529534,3818002⟩,
  ⟨3529497,3817969⟩,
  ⟨3529459,3817935⟩,
  ⟨3529421,3817902⟩,
  ⟨3529384,3817868⟩,
  ⟨3529346,3817835⟩,
  ⟨3529309,3817801⟩,
  ⟨3529271,3817768⟩,
  ⟨3529233,3817734⟩,
  ⟨3529196,3817701⟩,
  ⟨3529158,3817667⟩,
  ⟨3529120,3817634⟩,
  ⟨3529083,3817600⟩,
  ⟨3529045,3817567⟩,
  ⟨3529007,3817533⟩,
  ⟨3528970,3817500⟩,
  ⟨3528932,3817466⟩,
  ⟨3528895,3817433⟩,
  ⟨3528857,3817399⟩,
  ⟨3528819,3817366⟩,
  ⟨3528782,3817332⟩,
  ⟨3528744,3817299⟩,
  ⟨3528706,3817265⟩,
  ⟨3528669,3817232⟩,
  ⟨3528631,3817198⟩,
  ⟨3528594,3817165⟩,
  ⟨3528556,3817131⟩,
  ⟨3528518,3817098⟩
]

theorem screenB531900Block14720_14752 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14720 screenB531900Boundary14752 screenB531900Rows14720_14752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 14720 screenB531900Rows14720_14752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows14752_14784 : List CellEndpoint := [
  ⟨3528481,3817065⟩,
  ⟨3528443,3817031⟩,
  ⟨3528406,3816998⟩,
  ⟨3528368,3816964⟩,
  ⟨3528330,3816931⟩,
  ⟨3528293,3816897⟩,
  ⟨3528255,3816864⟩,
  ⟨3528218,3816830⟩,
  ⟨3528180,3816797⟩,
  ⟨3528143,3816763⟩,
  ⟨3528105,3816730⟩,
  ⟨3528067,3816697⟩,
  ⟨3528030,3816663⟩,
  ⟨3527992,3816630⟩,
  ⟨3527955,3816596⟩,
  ⟨3527917,3816563⟩,
  ⟨3527879,3816529⟩,
  ⟨3527842,3816496⟩,
  ⟨3527804,3816463⟩,
  ⟨3527767,3816429⟩,
  ⟨3527729,3816396⟩,
  ⟨3527692,3816362⟩,
  ⟨3527654,3816329⟩,
  ⟨3527617,3816295⟩,
  ⟨3527579,3816262⟩,
  ⟨3527541,3816229⟩,
  ⟨3527504,3816195⟩,
  ⟨3527466,3816162⟩,
  ⟨3527429,3816128⟩,
  ⟨3527391,3816095⟩,
  ⟨3527354,3816062⟩,
  ⟨3527316,3816028⟩
]

theorem screenB531900Block14752_14784 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14752 screenB531900Boundary14784 screenB531900Rows14752_14784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 14752 screenB531900Rows14752_14784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows14784_14816 : List CellEndpoint := [
  ⟨3527279,3815995⟩,
  ⟨3527241,3815961⟩,
  ⟨3527204,3815928⟩,
  ⟨3527166,3815895⟩,
  ⟨3527129,3815861⟩,
  ⟨3527091,3815828⟩,
  ⟨3527053,3815794⟩,
  ⟨3527016,3815761⟩,
  ⟨3526978,3815728⟩,
  ⟨3526941,3815694⟩,
  ⟨3526903,3815661⟩,
  ⟨3526866,3815627⟩,
  ⟨3526828,3815594⟩,
  ⟨3526791,3815561⟩,
  ⟨3526753,3815527⟩,
  ⟨3526716,3815494⟩,
  ⟨3526678,3815461⟩,
  ⟨3526641,3815427⟩,
  ⟨3526603,3815394⟩,
  ⟨3526566,3815361⟩,
  ⟨3526528,3815327⟩,
  ⟨3526491,3815294⟩,
  ⟨3526453,3815260⟩,
  ⟨3526416,3815227⟩,
  ⟨3526378,3815194⟩,
  ⟨3526341,3815160⟩,
  ⟨3526303,3815127⟩,
  ⟨3526266,3815094⟩,
  ⟨3526228,3815060⟩,
  ⟨3526191,3815027⟩,
  ⟨3526154,3814994⟩,
  ⟨3526116,3814960⟩
]

theorem screenB531900Block14784_14816 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14784 screenB531900Boundary14816 screenB531900Rows14784_14816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 14784 screenB531900Rows14784_14816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows14816_14848 : List CellEndpoint := [
  ⟨3526079,3814927⟩,
  ⟨3526041,3814894⟩,
  ⟨3526004,3814860⟩,
  ⟨3525966,3814827⟩,
  ⟨3525929,3814794⟩,
  ⟨3525891,3814760⟩,
  ⟨3525854,3814727⟩,
  ⟨3525816,3814694⟩,
  ⟨3525779,3814660⟩,
  ⟨3525741,3814627⟩,
  ⟨3525704,3814594⟩,
  ⟨3525666,3814560⟩,
  ⟨3525629,3814527⟩,
  ⟨3525592,3814494⟩,
  ⟨3525554,3814461⟩,
  ⟨3525517,3814427⟩,
  ⟨3525479,3814394⟩,
  ⟨3525442,3814361⟩,
  ⟨3525404,3814327⟩,
  ⟨3525367,3814294⟩,
  ⟨3525329,3814261⟩,
  ⟨3525292,3814227⟩,
  ⟨3525255,3814194⟩,
  ⟨3525217,3814161⟩,
  ⟨3525180,3814128⟩,
  ⟨3525142,3814094⟩,
  ⟨3525105,3814061⟩,
  ⟨3525068,3814028⟩,
  ⟨3525030,3813994⟩,
  ⟨3524993,3813961⟩,
  ⟨3524955,3813928⟩,
  ⟨3524918,3813895⟩
]

theorem screenB531900Block14816_14848 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14816 screenB531900Boundary14848 screenB531900Rows14816_14848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 14816 screenB531900Rows14816_14848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows14848_14880 : List CellEndpoint := [
  ⟨3524880,3813861⟩,
  ⟨3524843,3813828⟩,
  ⟨3524806,3813795⟩,
  ⟨3524768,3813761⟩,
  ⟨3524731,3813728⟩,
  ⟨3524693,3813695⟩,
  ⟨3524656,3813662⟩,
  ⟨3524619,3813628⟩,
  ⟨3524581,3813595⟩,
  ⟨3524544,3813562⟩,
  ⟨3524506,3813529⟩,
  ⟨3524469,3813495⟩,
  ⟨3524432,3813462⟩,
  ⟨3524394,3813429⟩,
  ⟨3524357,3813396⟩,
  ⟨3524320,3813362⟩,
  ⟨3524282,3813329⟩,
  ⟨3524245,3813296⟩,
  ⟨3524207,3813263⟩,
  ⟨3524170,3813229⟩,
  ⟨3524133,3813196⟩,
  ⟨3524095,3813163⟩,
  ⟨3524058,3813130⟩,
  ⟨3524021,3813097⟩,
  ⟨3523983,3813063⟩,
  ⟨3523946,3813030⟩,
  ⟨3523908,3812997⟩,
  ⟨3523871,3812964⟩,
  ⟨3523834,3812930⟩,
  ⟨3523796,3812897⟩,
  ⟨3523759,3812864⟩,
  ⟨3523722,3812831⟩
]

theorem screenB531900Block14848_14880 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14848 screenB531900Boundary14880 screenB531900Rows14848_14880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 14848 screenB531900Rows14848_14880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows14880_14912 : List CellEndpoint := [
  ⟨3523684,3812798⟩,
  ⟨3523647,3812764⟩,
  ⟨3523610,3812731⟩,
  ⟨3523572,3812698⟩,
  ⟨3523535,3812665⟩,
  ⟨3523498,3812632⟩,
  ⟨3523460,3812598⟩,
  ⟨3523423,3812565⟩,
  ⟨3523386,3812532⟩,
  ⟨3523348,3812499⟩,
  ⟨3523311,3812466⟩,
  ⟨3523274,3812432⟩,
  ⟨3523236,3812399⟩,
  ⟨3523199,3812366⟩,
  ⟨3523162,3812333⟩,
  ⟨3523124,3812300⟩,
  ⟨3523087,3812267⟩,
  ⟨3523050,3812233⟩,
  ⟨3523012,3812200⟩,
  ⟨3522975,3812167⟩,
  ⟨3522938,3812134⟩,
  ⟨3522900,3812101⟩,
  ⟨3522863,3812068⟩,
  ⟨3522826,3812034⟩,
  ⟨3522789,3812001⟩,
  ⟨3522751,3811968⟩,
  ⟨3522714,3811935⟩,
  ⟨3522677,3811902⟩,
  ⟨3522639,3811869⟩,
  ⟨3522602,3811835⟩,
  ⟨3522565,3811802⟩,
  ⟨3522527,3811769⟩
]

theorem screenB531900Block14880_14912 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14880 screenB531900Boundary14912 screenB531900Rows14880_14912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 14880 screenB531900Rows14880_14912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows14912_14944 : List CellEndpoint := [
  ⟨3522490,3811736⟩,
  ⟨3522453,3811703⟩,
  ⟨3522416,3811670⟩,
  ⟨3522378,3811637⟩,
  ⟨3522341,3811603⟩,
  ⟨3522304,3811570⟩,
  ⟨3522266,3811537⟩,
  ⟨3522229,3811504⟩,
  ⟨3522192,3811471⟩,
  ⟨3522155,3811438⟩,
  ⟨3522117,3811405⟩,
  ⟨3522080,3811371⟩,
  ⟨3522043,3811338⟩,
  ⟨3522006,3811305⟩,
  ⟨3521968,3811272⟩,
  ⟨3521931,3811239⟩,
  ⟨3521894,3811206⟩,
  ⟨3521857,3811173⟩,
  ⟨3521819,3811140⟩,
  ⟨3521782,3811107⟩,
  ⟨3521745,3811073⟩,
  ⟨3521708,3811040⟩,
  ⟨3521670,3811007⟩,
  ⟨3521633,3810974⟩,
  ⟨3521596,3810941⟩,
  ⟨3521559,3810908⟩,
  ⟨3521521,3810875⟩,
  ⟨3521484,3810842⟩,
  ⟨3521447,3810809⟩,
  ⟨3521410,3810776⟩,
  ⟨3521372,3810743⟩,
  ⟨3521335,3810709⟩
]

theorem screenB531900Block14912_14944 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14912 screenB531900Boundary14944 screenB531900Rows14912_14944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 14912 screenB531900Rows14912_14944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows14944_14976 : List CellEndpoint := [
  ⟨3521298,3810676⟩,
  ⟨3521261,3810643⟩,
  ⟨3521224,3810610⟩,
  ⟨3521186,3810577⟩,
  ⟨3521149,3810544⟩,
  ⟨3521112,3810511⟩,
  ⟨3521075,3810478⟩,
  ⟨3521037,3810445⟩,
  ⟨3521000,3810412⟩,
  ⟨3520963,3810379⟩,
  ⟨3520926,3810346⟩,
  ⟨3520889,3810313⟩,
  ⟨3520851,3810279⟩,
  ⟨3520814,3810246⟩,
  ⟨3520777,3810213⟩,
  ⟨3520740,3810180⟩,
  ⟨3520703,3810147⟩,
  ⟨3520665,3810114⟩,
  ⟨3520628,3810081⟩,
  ⟨3520591,3810048⟩,
  ⟨3520554,3810015⟩,
  ⟨3520517,3809982⟩,
  ⟨3520480,3809949⟩,
  ⟨3520442,3809916⟩,
  ⟨3520405,3809883⟩,
  ⟨3520368,3809850⟩,
  ⟨3520331,3809817⟩,
  ⟨3520294,3809784⟩,
  ⟨3520256,3809751⟩,
  ⟨3520219,3809718⟩,
  ⟨3520182,3809685⟩,
  ⟨3520145,3809652⟩
]

theorem screenB531900Block14944_14976 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14944 screenB531900Boundary14976 screenB531900Rows14944_14976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 14944 screenB531900Rows14944_14976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows14976_15008 : List CellEndpoint := [
  ⟨3520108,3809619⟩,
  ⟨3520071,3809586⟩,
  ⟨3520034,3809553⟩,
  ⟨3519996,3809520⟩,
  ⟨3519959,3809487⟩,
  ⟨3519922,3809454⟩,
  ⟨3519885,3809421⟩,
  ⟨3519848,3809388⟩,
  ⟨3519811,3809355⟩,
  ⟨3519773,3809322⟩,
  ⟨3519736,3809289⟩,
  ⟨3519699,3809256⟩,
  ⟨3519662,3809223⟩,
  ⟨3519625,3809190⟩,
  ⟨3519588,3809157⟩,
  ⟨3519551,3809124⟩,
  ⟨3519513,3809091⟩,
  ⟨3519476,3809058⟩,
  ⟨3519439,3809025⟩,
  ⟨3519402,3808992⟩,
  ⟨3519365,3808959⟩,
  ⟨3519328,3808926⟩,
  ⟨3519291,3808893⟩,
  ⟨3519254,3808860⟩,
  ⟨3519217,3808827⟩,
  ⟨3519179,3808794⟩,
  ⟨3519142,3808761⟩,
  ⟨3519105,3808728⟩,
  ⟨3519068,3808695⟩,
  ⟨3519031,3808662⟩,
  ⟨3518994,3808629⟩,
  ⟨3518957,3808596⟩
]

theorem screenB531900Block14976_15008 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14976 screenB531900Boundary15008 screenB531900Rows14976_15008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 14976 screenB531900Rows14976_15008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows15008_15040 : List CellEndpoint := [
  ⟨3518920,3808563⟩,
  ⟨3518883,3808530⟩,
  ⟨3518845,3808497⟩,
  ⟨3518808,3808464⟩,
  ⟨3518771,3808431⟩,
  ⟨3518734,3808398⟩,
  ⟨3518697,3808365⟩,
  ⟨3518660,3808332⟩,
  ⟨3518623,3808299⟩,
  ⟨3518586,3808267⟩,
  ⟨3518549,3808234⟩,
  ⟨3518512,3808201⟩,
  ⟨3518475,3808168⟩,
  ⟨3518438,3808135⟩,
  ⟨3518400,3808102⟩,
  ⟨3518363,3808069⟩,
  ⟨3518326,3808036⟩,
  ⟨3518289,3808003⟩,
  ⟨3518252,3807970⟩,
  ⟨3518215,3807937⟩,
  ⟨3518178,3807904⟩,
  ⟨3518141,3807871⟩,
  ⟨3518104,3807838⟩,
  ⟨3518067,3807806⟩,
  ⟨3518030,3807773⟩,
  ⟨3517993,3807740⟩,
  ⟨3517956,3807707⟩,
  ⟨3517919,3807674⟩,
  ⟨3517882,3807641⟩,
  ⟨3517845,3807608⟩,
  ⟨3517808,3807575⟩,
  ⟨3517771,3807542⟩
]

theorem screenB531900Block15008_15040 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15008 screenB531900Boundary15040 screenB531900Rows15008_15040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 15008 screenB531900Rows15008_15040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows15040_15072 : List CellEndpoint := [
  ⟨3517733,3807509⟩,
  ⟨3517696,3807477⟩,
  ⟨3517659,3807444⟩,
  ⟨3517622,3807411⟩,
  ⟨3517585,3807378⟩,
  ⟨3517548,3807345⟩,
  ⟨3517511,3807312⟩,
  ⟨3517474,3807279⟩,
  ⟨3517437,3807246⟩,
  ⟨3517400,3807213⟩,
  ⟨3517363,3807181⟩,
  ⟨3517326,3807148⟩,
  ⟨3517289,3807115⟩,
  ⟨3517252,3807082⟩,
  ⟨3517215,3807049⟩,
  ⟨3517178,3807016⟩,
  ⟨3517141,3806983⟩,
  ⟨3517104,3806950⟩,
  ⟨3517067,3806918⟩,
  ⟨3517030,3806885⟩,
  ⟨3516993,3806852⟩,
  ⟨3516956,3806819⟩,
  ⟨3516919,3806786⟩,
  ⟨3516882,3806753⟩,
  ⟨3516845,3806720⟩,
  ⟨3516808,3806688⟩,
  ⟨3516771,3806655⟩,
  ⟨3516734,3806622⟩,
  ⟨3516697,3806589⟩,
  ⟨3516660,3806556⟩,
  ⟨3516623,3806523⟩,
  ⟨3516586,3806491⟩
]

theorem screenB531900Block15040_15072 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15040 screenB531900Boundary15072 screenB531900Rows15040_15072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 15040 screenB531900Rows15040_15072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows15072_15104 : List CellEndpoint := [
  ⟨3516549,3806458⟩,
  ⟨3516512,3806425⟩,
  ⟨3516475,3806392⟩,
  ⟨3516438,3806359⟩,
  ⟨3516401,3806326⟩,
  ⟨3516364,3806294⟩,
  ⟨3516327,3806261⟩,
  ⟨3516290,3806228⟩,
  ⟨3516253,3806195⟩,
  ⟨3516216,3806162⟩,
  ⟨3516179,3806129⟩,
  ⟨3516142,3806097⟩,
  ⟨3516105,3806064⟩,
  ⟨3516069,3806031⟩,
  ⟨3516032,3805998⟩,
  ⟨3515995,3805965⟩,
  ⟨3515958,3805933⟩,
  ⟨3515921,3805900⟩,
  ⟨3515884,3805867⟩,
  ⟨3515847,3805834⟩,
  ⟨3515810,3805801⟩,
  ⟨3515773,3805769⟩,
  ⟨3515736,3805736⟩,
  ⟨3515699,3805703⟩,
  ⟨3515662,3805670⟩,
  ⟨3515625,3805637⟩,
  ⟨3515588,3805605⟩,
  ⟨3515551,3805572⟩,
  ⟨3515514,3805539⟩,
  ⟨3515477,3805506⟩,
  ⟨3515441,3805474⟩,
  ⟨3515404,3805441⟩
]

theorem screenB531900Block15072_15104 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15072 screenB531900Boundary15104 screenB531900Rows15072_15104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 15072 screenB531900Rows15072_15104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows15104_15136 : List CellEndpoint := [
  ⟨3515367,3805408⟩,
  ⟨3515330,3805375⟩,
  ⟨3515293,3805342⟩,
  ⟨3515256,3805310⟩,
  ⟨3515219,3805277⟩,
  ⟨3515182,3805244⟩,
  ⟨3515145,3805211⟩,
  ⟨3515108,3805179⟩,
  ⟨3515071,3805146⟩,
  ⟨3515035,3805113⟩,
  ⟨3514998,3805080⟩,
  ⟨3514961,3805048⟩,
  ⟨3514924,3805015⟩,
  ⟨3514887,3804982⟩,
  ⟨3514850,3804949⟩,
  ⟨3514813,3804917⟩,
  ⟨3514776,3804884⟩,
  ⟨3514739,3804851⟩,
  ⟨3514702,3804818⟩,
  ⟨3514666,3804786⟩,
  ⟨3514629,3804753⟩,
  ⟨3514592,3804720⟩,
  ⟨3514555,3804688⟩,
  ⟨3514518,3804655⟩,
  ⟨3514481,3804622⟩,
  ⟨3514444,3804589⟩,
  ⟨3514407,3804557⟩,
  ⟨3514371,3804524⟩,
  ⟨3514334,3804491⟩,
  ⟨3514297,3804458⟩,
  ⟨3514260,3804426⟩,
  ⟨3514223,3804393⟩
]

theorem screenB531900Block15104_15136 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15104 screenB531900Boundary15136 screenB531900Rows15104_15136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 15104 screenB531900Rows15104_15136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows15136_15168 : List CellEndpoint := [
  ⟨3514186,3804360⟩,
  ⟨3514149,3804328⟩,
  ⟨3514113,3804295⟩,
  ⟨3514076,3804262⟩,
  ⟨3514039,3804229⟩,
  ⟨3514002,3804197⟩,
  ⟨3513965,3804164⟩,
  ⟨3513928,3804131⟩,
  ⟨3513891,3804099⟩,
  ⟨3513855,3804066⟩,
  ⟨3513818,3804033⟩,
  ⟨3513781,3804001⟩,
  ⟨3513744,3803968⟩,
  ⟨3513707,3803935⟩,
  ⟨3513670,3803903⟩,
  ⟨3513634,3803870⟩,
  ⟨3513597,3803837⟩,
  ⟨3513560,3803804⟩,
  ⟨3513523,3803772⟩,
  ⟨3513486,3803739⟩,
  ⟨3513449,3803706⟩,
  ⟨3513413,3803674⟩,
  ⟨3513376,3803641⟩,
  ⟨3513339,3803608⟩,
  ⟨3513302,3803576⟩,
  ⟨3513265,3803543⟩,
  ⟨3513229,3803510⟩,
  ⟨3513192,3803478⟩,
  ⟨3513155,3803445⟩,
  ⟨3513118,3803412⟩,
  ⟨3513081,3803380⟩,
  ⟨3513045,3803347⟩
]

theorem screenB531900Block15136_15168 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15136 screenB531900Boundary15168 screenB531900Rows15136_15168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 15136 screenB531900Rows15136_15168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows15168_15200 : List CellEndpoint := [
  ⟨3513008,3803315⟩,
  ⟨3512971,3803282⟩,
  ⟨3512934,3803249⟩,
  ⟨3512897,3803217⟩,
  ⟨3512861,3803184⟩,
  ⟨3512824,3803151⟩,
  ⟨3512787,3803119⟩,
  ⟨3512750,3803086⟩,
  ⟨3512714,3803053⟩,
  ⟨3512677,3803021⟩,
  ⟨3512640,3802988⟩,
  ⟨3512603,3802955⟩,
  ⟨3512566,3802923⟩,
  ⟨3512530,3802890⟩,
  ⟨3512493,3802858⟩,
  ⟨3512456,3802825⟩,
  ⟨3512419,3802792⟩,
  ⟨3512383,3802760⟩,
  ⟨3512346,3802727⟩,
  ⟨3512309,3802695⟩,
  ⟨3512272,3802662⟩,
  ⟨3512236,3802629⟩,
  ⟨3512199,3802597⟩,
  ⟨3512162,3802564⟩,
  ⟨3512125,3802531⟩,
  ⟨3512089,3802499⟩,
  ⟨3512052,3802466⟩,
  ⟨3512015,3802434⟩,
  ⟨3511978,3802401⟩,
  ⟨3511942,3802368⟩,
  ⟨3511905,3802336⟩,
  ⟨3511868,3802303⟩
]

theorem screenB531900Block15168_15200 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15168 screenB531900Boundary15200 screenB531900Rows15168_15200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 15168 screenB531900Rows15168_15200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows15200_15232 : List CellEndpoint := [
  ⟨3511831,3802271⟩,
  ⟨3511795,3802238⟩,
  ⟨3511758,3802206⟩,
  ⟨3511721,3802173⟩,
  ⟨3511684,3802140⟩,
  ⟨3511648,3802108⟩,
  ⟨3511611,3802075⟩,
  ⟨3511574,3802043⟩,
  ⟨3511538,3802010⟩,
  ⟨3511501,3801977⟩,
  ⟨3511464,3801945⟩,
  ⟨3511427,3801912⟩,
  ⟨3511391,3801880⟩,
  ⟨3511354,3801847⟩,
  ⟨3511317,3801815⟩,
  ⟨3511281,3801782⟩,
  ⟨3511244,3801749⟩,
  ⟨3511207,3801717⟩,
  ⟨3511170,3801684⟩,
  ⟨3511134,3801652⟩,
  ⟨3511097,3801619⟩,
  ⟨3511060,3801587⟩,
  ⟨3511024,3801554⟩,
  ⟨3510987,3801522⟩,
  ⟨3510950,3801489⟩,
  ⟨3510914,3801457⟩,
  ⟨3510877,3801424⟩,
  ⟨3510840,3801391⟩,
  ⟨3510803,3801359⟩,
  ⟨3510767,3801326⟩,
  ⟨3510730,3801294⟩,
  ⟨3510693,3801261⟩
]

theorem screenB531900Block15200_15232 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15200 screenB531900Boundary15232 screenB531900Rows15200_15232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 15200 screenB531900Rows15200_15232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows15232_15264 : List CellEndpoint := [
  ⟨3510657,3801229⟩,
  ⟨3510620,3801196⟩,
  ⟨3510583,3801164⟩,
  ⟨3510547,3801131⟩,
  ⟨3510510,3801099⟩,
  ⟨3510473,3801066⟩,
  ⟨3510437,3801034⟩,
  ⟨3510400,3801001⟩,
  ⟨3510363,3800969⟩,
  ⟨3510327,3800936⟩,
  ⟨3510290,3800904⟩,
  ⟨3510253,3800871⟩,
  ⟨3510217,3800839⟩,
  ⟨3510180,3800806⟩,
  ⟨3510143,3800774⟩,
  ⟨3510107,3800741⟩,
  ⟨3510070,3800709⟩,
  ⟨3510033,3800676⟩,
  ⟨3509997,3800644⟩,
  ⟨3509960,3800611⟩,
  ⟨3509923,3800579⟩,
  ⟨3509887,3800546⟩,
  ⟨3509850,3800514⟩,
  ⟨3509813,3800481⟩,
  ⟨3509777,3800449⟩,
  ⟨3509740,3800416⟩,
  ⟨3509704,3800384⟩,
  ⟨3509667,3800351⟩,
  ⟨3509630,3800319⟩,
  ⟨3509594,3800286⟩,
  ⟨3509557,3800254⟩,
  ⟨3509520,3800221⟩
]

theorem screenB531900Block15232_15264 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15232 screenB531900Boundary15264 screenB531900Rows15232_15264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 15232 screenB531900Rows15232_15264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows15264_15296 : List CellEndpoint := [
  ⟨3509484,3800189⟩,
  ⟨3509447,3800156⟩,
  ⟨3509411,3800124⟩,
  ⟨3509374,3800091⟩,
  ⟨3509337,3800059⟩,
  ⟨3509301,3800027⟩,
  ⟨3509264,3799994⟩,
  ⟨3509228,3799962⟩,
  ⟨3509191,3799929⟩,
  ⟨3509154,3799897⟩,
  ⟨3509118,3799864⟩,
  ⟨3509081,3799832⟩,
  ⟨3509044,3799799⟩,
  ⟨3509008,3799767⟩,
  ⟨3508971,3799734⟩,
  ⟨3508935,3799702⟩,
  ⟨3508898,3799670⟩,
  ⟨3508862,3799637⟩,
  ⟨3508825,3799605⟩,
  ⟨3508788,3799572⟩,
  ⟨3508752,3799540⟩,
  ⟨3508715,3799507⟩,
  ⟨3508679,3799475⟩,
  ⟨3508642,3799443⟩,
  ⟨3508605,3799410⟩,
  ⟨3508569,3799378⟩,
  ⟨3508532,3799345⟩,
  ⟨3508496,3799313⟩,
  ⟨3508459,3799280⟩,
  ⟨3508423,3799248⟩,
  ⟨3508386,3799216⟩,
  ⟨3508349,3799183⟩
]

theorem screenB531900Block15264_15296 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15264 screenB531900Boundary15296 screenB531900Rows15264_15296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 15264 screenB531900Rows15264_15296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows15296_15328 : List CellEndpoint := [
  ⟨3508313,3799151⟩,
  ⟨3508276,3799118⟩,
  ⟨3508240,3799086⟩,
  ⟨3508203,3799054⟩,
  ⟨3508167,3799021⟩,
  ⟨3508130,3798989⟩,
  ⟨3508094,3798956⟩,
  ⟨3508057,3798924⟩,
  ⟨3508020,3798892⟩,
  ⟨3507984,3798859⟩,
  ⟨3507947,3798827⟩,
  ⟨3507911,3798794⟩,
  ⟨3507874,3798762⟩,
  ⟨3507838,3798730⟩,
  ⟨3507801,3798697⟩,
  ⟨3507765,3798665⟩,
  ⟨3507728,3798632⟩,
  ⟨3507692,3798600⟩,
  ⟨3507655,3798568⟩,
  ⟨3507619,3798535⟩,
  ⟨3507582,3798503⟩,
  ⟨3507546,3798471⟩,
  ⟨3507509,3798438⟩,
  ⟨3507473,3798406⟩,
  ⟨3507436,3798374⟩,
  ⟨3507400,3798341⟩,
  ⟨3507363,3798309⟩,
  ⟨3507327,3798276⟩,
  ⟨3507290,3798244⟩,
  ⟨3507253,3798212⟩,
  ⟨3507217,3798179⟩,
  ⟨3507180,3798147⟩
]

theorem screenB531900Block15296_15328 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15296 screenB531900Boundary15328 screenB531900Rows15296_15328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 15296 screenB531900Rows15296_15328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows15328_15360 : List CellEndpoint := [
  ⟨3507144,3798115⟩,
  ⟨3507107,3798082⟩,
  ⟨3507071,3798050⟩,
  ⟨3507035,3798018⟩,
  ⟨3506998,3797985⟩,
  ⟨3506962,3797953⟩,
  ⟨3506925,3797921⟩,
  ⟨3506889,3797888⟩,
  ⟨3506852,3797856⟩,
  ⟨3506816,3797824⟩,
  ⟨3506779,3797791⟩,
  ⟨3506743,3797759⟩,
  ⟨3506706,3797727⟩,
  ⟨3506670,3797694⟩,
  ⟨3506633,3797662⟩,
  ⟨3506597,3797630⟩,
  ⟨3506560,3797597⟩,
  ⟨3506524,3797565⟩,
  ⟨3506487,3797533⟩,
  ⟨3506451,3797500⟩,
  ⟨3506414,3797468⟩,
  ⟨3506378,3797436⟩,
  ⟨3506342,3797403⟩,
  ⟨3506305,3797371⟩,
  ⟨3506269,3797339⟩,
  ⟨3506232,3797307⟩,
  ⟨3506196,3797274⟩,
  ⟨3506159,3797242⟩,
  ⟨3506123,3797210⟩,
  ⟨3506086,3797177⟩,
  ⟨3506050,3797145⟩,
  ⟨3506013,3797113⟩
]

theorem screenB531900Block15328_15360 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15328 screenB531900Boundary15360 screenB531900Rows15328_15360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 15328 screenB531900Rows15328_15360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows14336_14400 : List CellEndpoint := screenB531900Rows14336_14368++screenB531900Rows14368_14400
theorem screenB531900Block14336_14400 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14336 screenB531900Boundary14400 screenB531900Rows14336_14400 :=
  screenB531900Block14336_14368.append screenB531900Block14368_14400

def screenB531900Rows14400_14464 : List CellEndpoint := screenB531900Rows14400_14432++screenB531900Rows14432_14464
theorem screenB531900Block14400_14464 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14400 screenB531900Boundary14464 screenB531900Rows14400_14464 :=
  screenB531900Block14400_14432.append screenB531900Block14432_14464

def screenB531900Rows14336_14464 : List CellEndpoint := screenB531900Rows14336_14400++screenB531900Rows14400_14464
theorem screenB531900Block14336_14464 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14336 screenB531900Boundary14464 screenB531900Rows14336_14464 :=
  screenB531900Block14336_14400.append screenB531900Block14400_14464

def screenB531900Rows14464_14528 : List CellEndpoint := screenB531900Rows14464_14496++screenB531900Rows14496_14528
theorem screenB531900Block14464_14528 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14464 screenB531900Boundary14528 screenB531900Rows14464_14528 :=
  screenB531900Block14464_14496.append screenB531900Block14496_14528

def screenB531900Rows14528_14592 : List CellEndpoint := screenB531900Rows14528_14560++screenB531900Rows14560_14592
theorem screenB531900Block14528_14592 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14528 screenB531900Boundary14592 screenB531900Rows14528_14592 :=
  screenB531900Block14528_14560.append screenB531900Block14560_14592

def screenB531900Rows14464_14592 : List CellEndpoint := screenB531900Rows14464_14528++screenB531900Rows14528_14592
theorem screenB531900Block14464_14592 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14464 screenB531900Boundary14592 screenB531900Rows14464_14592 :=
  screenB531900Block14464_14528.append screenB531900Block14528_14592

def screenB531900Rows14336_14592 : List CellEndpoint := screenB531900Rows14336_14464++screenB531900Rows14464_14592
theorem screenB531900Block14336_14592 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14336 screenB531900Boundary14592 screenB531900Rows14336_14592 :=
  screenB531900Block14336_14464.append screenB531900Block14464_14592

def screenB531900Rows14592_14656 : List CellEndpoint := screenB531900Rows14592_14624++screenB531900Rows14624_14656
theorem screenB531900Block14592_14656 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14592 screenB531900Boundary14656 screenB531900Rows14592_14656 :=
  screenB531900Block14592_14624.append screenB531900Block14624_14656

def screenB531900Rows14656_14720 : List CellEndpoint := screenB531900Rows14656_14688++screenB531900Rows14688_14720
theorem screenB531900Block14656_14720 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14656 screenB531900Boundary14720 screenB531900Rows14656_14720 :=
  screenB531900Block14656_14688.append screenB531900Block14688_14720

def screenB531900Rows14592_14720 : List CellEndpoint := screenB531900Rows14592_14656++screenB531900Rows14656_14720
theorem screenB531900Block14592_14720 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14592 screenB531900Boundary14720 screenB531900Rows14592_14720 :=
  screenB531900Block14592_14656.append screenB531900Block14656_14720

def screenB531900Rows14720_14784 : List CellEndpoint := screenB531900Rows14720_14752++screenB531900Rows14752_14784
theorem screenB531900Block14720_14784 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14720 screenB531900Boundary14784 screenB531900Rows14720_14784 :=
  screenB531900Block14720_14752.append screenB531900Block14752_14784

def screenB531900Rows14784_14848 : List CellEndpoint := screenB531900Rows14784_14816++screenB531900Rows14816_14848
theorem screenB531900Block14784_14848 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14784 screenB531900Boundary14848 screenB531900Rows14784_14848 :=
  screenB531900Block14784_14816.append screenB531900Block14816_14848

def screenB531900Rows14720_14848 : List CellEndpoint := screenB531900Rows14720_14784++screenB531900Rows14784_14848
theorem screenB531900Block14720_14848 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14720 screenB531900Boundary14848 screenB531900Rows14720_14848 :=
  screenB531900Block14720_14784.append screenB531900Block14784_14848

def screenB531900Rows14592_14848 : List CellEndpoint := screenB531900Rows14592_14720++screenB531900Rows14720_14848
theorem screenB531900Block14592_14848 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14592 screenB531900Boundary14848 screenB531900Rows14592_14848 :=
  screenB531900Block14592_14720.append screenB531900Block14720_14848

def screenB531900Rows14336_14848 : List CellEndpoint := screenB531900Rows14336_14592++screenB531900Rows14592_14848
theorem screenB531900Block14336_14848 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14336 screenB531900Boundary14848 screenB531900Rows14336_14848 :=
  screenB531900Block14336_14592.append screenB531900Block14592_14848

def screenB531900Rows14848_14912 : List CellEndpoint := screenB531900Rows14848_14880++screenB531900Rows14880_14912
theorem screenB531900Block14848_14912 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14848 screenB531900Boundary14912 screenB531900Rows14848_14912 :=
  screenB531900Block14848_14880.append screenB531900Block14880_14912

def screenB531900Rows14912_14976 : List CellEndpoint := screenB531900Rows14912_14944++screenB531900Rows14944_14976
theorem screenB531900Block14912_14976 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14912 screenB531900Boundary14976 screenB531900Rows14912_14976 :=
  screenB531900Block14912_14944.append screenB531900Block14944_14976

def screenB531900Rows14848_14976 : List CellEndpoint := screenB531900Rows14848_14912++screenB531900Rows14912_14976
theorem screenB531900Block14848_14976 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14848 screenB531900Boundary14976 screenB531900Rows14848_14976 :=
  screenB531900Block14848_14912.append screenB531900Block14912_14976

def screenB531900Rows14976_15040 : List CellEndpoint := screenB531900Rows14976_15008++screenB531900Rows15008_15040
theorem screenB531900Block14976_15040 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14976 screenB531900Boundary15040 screenB531900Rows14976_15040 :=
  screenB531900Block14976_15008.append screenB531900Block15008_15040

def screenB531900Rows15040_15104 : List CellEndpoint := screenB531900Rows15040_15072++screenB531900Rows15072_15104
theorem screenB531900Block15040_15104 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15040 screenB531900Boundary15104 screenB531900Rows15040_15104 :=
  screenB531900Block15040_15072.append screenB531900Block15072_15104

def screenB531900Rows14976_15104 : List CellEndpoint := screenB531900Rows14976_15040++screenB531900Rows15040_15104
theorem screenB531900Block14976_15104 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14976 screenB531900Boundary15104 screenB531900Rows14976_15104 :=
  screenB531900Block14976_15040.append screenB531900Block15040_15104

def screenB531900Rows14848_15104 : List CellEndpoint := screenB531900Rows14848_14976++screenB531900Rows14976_15104
theorem screenB531900Block14848_15104 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14848 screenB531900Boundary15104 screenB531900Rows14848_15104 :=
  screenB531900Block14848_14976.append screenB531900Block14976_15104

def screenB531900Rows15104_15168 : List CellEndpoint := screenB531900Rows15104_15136++screenB531900Rows15136_15168
theorem screenB531900Block15104_15168 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15104 screenB531900Boundary15168 screenB531900Rows15104_15168 :=
  screenB531900Block15104_15136.append screenB531900Block15136_15168

def screenB531900Rows15168_15232 : List CellEndpoint := screenB531900Rows15168_15200++screenB531900Rows15200_15232
theorem screenB531900Block15168_15232 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15168 screenB531900Boundary15232 screenB531900Rows15168_15232 :=
  screenB531900Block15168_15200.append screenB531900Block15200_15232

def screenB531900Rows15104_15232 : List CellEndpoint := screenB531900Rows15104_15168++screenB531900Rows15168_15232
theorem screenB531900Block15104_15232 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15104 screenB531900Boundary15232 screenB531900Rows15104_15232 :=
  screenB531900Block15104_15168.append screenB531900Block15168_15232

def screenB531900Rows15232_15296 : List CellEndpoint := screenB531900Rows15232_15264++screenB531900Rows15264_15296
theorem screenB531900Block15232_15296 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15232 screenB531900Boundary15296 screenB531900Rows15232_15296 :=
  screenB531900Block15232_15264.append screenB531900Block15264_15296

def screenB531900Rows15296_15360 : List CellEndpoint := screenB531900Rows15296_15328++screenB531900Rows15328_15360
theorem screenB531900Block15296_15360 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15296 screenB531900Boundary15360 screenB531900Rows15296_15360 :=
  screenB531900Block15296_15328.append screenB531900Block15328_15360

def screenB531900Rows15232_15360 : List CellEndpoint := screenB531900Rows15232_15296++screenB531900Rows15296_15360
theorem screenB531900Block15232_15360 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15232 screenB531900Boundary15360 screenB531900Rows15232_15360 :=
  screenB531900Block15232_15296.append screenB531900Block15296_15360

def screenB531900Rows15104_15360 : List CellEndpoint := screenB531900Rows15104_15232++screenB531900Rows15232_15360
theorem screenB531900Block15104_15360 : GridCertificateBlock screenB531900Parameters screenB531900Boundary15104 screenB531900Boundary15360 screenB531900Rows15104_15360 :=
  screenB531900Block15104_15232.append screenB531900Block15232_15360

def screenB531900Rows14848_15360 : List CellEndpoint := screenB531900Rows14848_15104++screenB531900Rows15104_15360
theorem screenB531900Block14848_15360 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14848 screenB531900Boundary15360 screenB531900Rows14848_15360 :=
  screenB531900Block14848_15104.append screenB531900Block15104_15360

def screenB531900Rows14336_15360 : List CellEndpoint := screenB531900Rows14336_14848++screenB531900Rows14848_15360
theorem screenB531900Block14336_15360 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14336 screenB531900Boundary15360 screenB531900Rows14336_15360 :=
  screenB531900Block14336_14848.append screenB531900Block14848_15360

end V8.RealModel.ScreenGrid
