import V8Math.ScreenA537900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA537900Rows07168_07200 : List CellEndpoint := [
  ⟨3903876,4162179⟩,
  ⟨3903808,4162115⟩,
  ⟨3903740,4162051⟩,
  ⟨3903673,4161988⟩,
  ⟨3903605,4161924⟩,
  ⟨3903537,4161860⟩,
  ⟨3903470,4161797⟩,
  ⟨3903402,4161733⟩,
  ⟨3903334,4161669⟩,
  ⟨3903267,4161606⟩,
  ⟨3903199,4161542⟩,
  ⟨3903132,4161478⟩,
  ⟨3903064,4161415⟩,
  ⟨3902997,4161351⟩,
  ⟨3902929,4161288⟩,
  ⟨3902861,4161224⟩,
  ⟨3902794,4161161⟩,
  ⟨3902726,4161097⟩,
  ⟨3902659,4161033⟩,
  ⟨3902591,4160970⟩,
  ⟨3902524,4160906⟩,
  ⟨3902456,4160843⟩,
  ⟨3902389,4160779⟩,
  ⟨3902321,4160716⟩,
  ⟨3902254,4160652⟩,
  ⟨3902186,4160589⟩,
  ⟨3902119,4160525⟩,
  ⟨3902051,4160462⟩,
  ⟨3901984,4160398⟩,
  ⟨3901916,4160335⟩,
  ⟨3901849,4160271⟩,
  ⟨3901782,4160208⟩
]

theorem screenA537900Block07168_07200 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07168 screenA537900Boundary07200 screenA537900Rows07168_07200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 7168 screenA537900Rows07168_07200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows07200_07232 : List CellEndpoint := [
  ⟨3901714,4160144⟩,
  ⟨3901647,4160081⟩,
  ⟨3901579,4160018⟩,
  ⟨3901512,4159954⟩,
  ⟨3901445,4159891⟩,
  ⟨3901377,4159827⟩,
  ⟨3901310,4159764⟩,
  ⟨3901243,4159701⟩,
  ⟨3901175,4159637⟩,
  ⟨3901108,4159574⟩,
  ⟨3901040,4159510⟩,
  ⟨3900973,4159447⟩,
  ⟨3900906,4159384⟩,
  ⟨3900839,4159320⟩,
  ⟨3900771,4159257⟩,
  ⟨3900704,4159194⟩,
  ⟨3900637,4159130⟩,
  ⟨3900569,4159067⟩,
  ⟨3900502,4159004⟩,
  ⟨3900435,4158940⟩,
  ⟨3900368,4158877⟩,
  ⟨3900300,4158814⟩,
  ⟨3900233,4158751⟩,
  ⟨3900166,4158687⟩,
  ⟨3900099,4158624⟩,
  ⟨3900031,4158561⟩,
  ⟨3899964,4158498⟩,
  ⟨3899897,4158434⟩,
  ⟨3899830,4158371⟩,
  ⟨3899763,4158308⟩,
  ⟨3899695,4158245⟩,
  ⟨3899628,4158182⟩
]

theorem screenA537900Block07200_07232 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07200 screenA537900Boundary07232 screenA537900Rows07200_07232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 7200 screenA537900Rows07200_07232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows07232_07264 : List CellEndpoint := [
  ⟨3899561,4158118⟩,
  ⟨3899494,4158055⟩,
  ⟨3899427,4157992⟩,
  ⟨3899360,4157929⟩,
  ⟨3899293,4157866⟩,
  ⟨3899225,4157803⟩,
  ⟨3899158,4157739⟩,
  ⟨3899091,4157676⟩,
  ⟨3899024,4157613⟩,
  ⟨3898957,4157550⟩,
  ⟨3898890,4157487⟩,
  ⟨3898823,4157424⟩,
  ⟨3898756,4157361⟩,
  ⟨3898689,4157298⟩,
  ⟨3898622,4157234⟩,
  ⟨3898555,4157171⟩,
  ⟨3898488,4157108⟩,
  ⟨3898421,4157045⟩,
  ⟨3898354,4156982⟩,
  ⟨3898287,4156919⟩,
  ⟨3898220,4156856⟩,
  ⟨3898153,4156793⟩,
  ⟨3898086,4156730⟩,
  ⟨3898019,4156667⟩,
  ⟨3897952,4156604⟩,
  ⟨3897885,4156541⟩,
  ⟨3897818,4156478⟩,
  ⟨3897751,4156415⟩,
  ⟨3897684,4156352⟩,
  ⟨3897617,4156289⟩,
  ⟨3897550,4156226⟩,
  ⟨3897483,4156163⟩
]

theorem screenA537900Block07232_07264 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07232 screenA537900Boundary07264 screenA537900Rows07232_07264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 7232 screenA537900Rows07232_07264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows07264_07296 : List CellEndpoint := [
  ⟨3897416,4156100⟩,
  ⟨3897349,4156037⟩,
  ⟨3897283,4155974⟩,
  ⟨3897216,4155912⟩,
  ⟨3897149,4155849⟩,
  ⟨3897082,4155786⟩,
  ⟨3897015,4155723⟩,
  ⟨3896948,4155660⟩,
  ⟨3896881,4155597⟩,
  ⟨3896815,4155534⟩,
  ⟨3896748,4155471⟩,
  ⟨3896681,4155408⟩,
  ⟨3896614,4155346⟩,
  ⟨3896547,4155283⟩,
  ⟨3896481,4155220⟩,
  ⟨3896414,4155157⟩,
  ⟨3896347,4155094⟩,
  ⟨3896280,4155032⟩,
  ⟨3896213,4154969⟩,
  ⟨3896147,4154906⟩,
  ⟨3896080,4154843⟩,
  ⟨3896013,4154780⟩,
  ⟨3895946,4154718⟩,
  ⟨3895880,4154655⟩,
  ⟨3895813,4154592⟩,
  ⟨3895746,4154529⟩,
  ⟨3895680,4154467⟩,
  ⟨3895613,4154404⟩,
  ⟨3895546,4154341⟩,
  ⟨3895480,4154278⟩,
  ⟨3895413,4154216⟩,
  ⟨3895346,4154153⟩
]

theorem screenA537900Block07264_07296 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07264 screenA537900Boundary07296 screenA537900Rows07264_07296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 7264 screenA537900Rows07264_07296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows07296_07328 : List CellEndpoint := [
  ⟨3895280,4154090⟩,
  ⟨3895213,4154028⟩,
  ⟨3895146,4153965⟩,
  ⟨3895080,4153902⟩,
  ⟨3895013,4153840⟩,
  ⟨3894947,4153777⟩,
  ⟨3894880,4153714⟩,
  ⟨3894813,4153652⟩,
  ⟨3894747,4153589⟩,
  ⟨3894680,4153526⟩,
  ⟨3894614,4153464⟩,
  ⟨3894547,4153401⟩,
  ⟨3894481,4153339⟩,
  ⟨3894414,4153276⟩,
  ⟨3894347,4153213⟩,
  ⟨3894281,4153151⟩,
  ⟨3894214,4153088⟩,
  ⟨3894148,4153026⟩,
  ⟨3894081,4152963⟩,
  ⟨3894015,4152901⟩,
  ⟨3893948,4152838⟩,
  ⟨3893882,4152776⟩,
  ⟨3893815,4152713⟩,
  ⟨3893749,4152650⟩,
  ⟨3893683,4152588⟩,
  ⟨3893616,4152525⟩,
  ⟨3893550,4152463⟩,
  ⟨3893483,4152400⟩,
  ⟨3893417,4152338⟩,
  ⟨3893350,4152276⟩,
  ⟨3893284,4152213⟩,
  ⟨3893218,4152151⟩
]

theorem screenA537900Block07296_07328 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07296 screenA537900Boundary07328 screenA537900Rows07296_07328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 7296 screenA537900Rows07296_07328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows07328_07360 : List CellEndpoint := [
  ⟨3893151,4152088⟩,
  ⟨3893085,4152026⟩,
  ⟨3893018,4151963⟩,
  ⟨3892952,4151901⟩,
  ⟨3892886,4151838⟩,
  ⟨3892819,4151776⟩,
  ⟨3892753,4151714⟩,
  ⟨3892687,4151651⟩,
  ⟨3892620,4151589⟩,
  ⟨3892554,4151527⟩,
  ⟨3892488,4151464⟩,
  ⟨3892421,4151402⟩,
  ⟨3892355,4151339⟩,
  ⟨3892289,4151277⟩,
  ⟨3892223,4151215⟩,
  ⟨3892156,4151152⟩,
  ⟨3892090,4151090⟩,
  ⟨3892024,4151028⟩,
  ⟨3891958,4150965⟩,
  ⟨3891891,4150903⟩,
  ⟨3891825,4150841⟩,
  ⟨3891759,4150779⟩,
  ⟨3891693,4150716⟩,
  ⟨3891626,4150654⟩,
  ⟨3891560,4150592⟩,
  ⟨3891494,4150530⟩,
  ⟨3891428,4150467⟩,
  ⟨3891362,4150405⟩,
  ⟨3891295,4150343⟩,
  ⟨3891229,4150281⟩,
  ⟨3891163,4150218⟩,
  ⟨3891097,4150156⟩
]

theorem screenA537900Block07328_07360 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07328 screenA537900Boundary07360 screenA537900Rows07328_07360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 7328 screenA537900Rows07328_07360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows07360_07392 : List CellEndpoint := [
  ⟨3891031,4150094⟩,
  ⟨3890965,4150032⟩,
  ⟨3890898,4149970⟩,
  ⟨3890832,4149907⟩,
  ⟨3890766,4149845⟩,
  ⟨3890700,4149783⟩,
  ⟨3890634,4149721⟩,
  ⟨3890568,4149659⟩,
  ⟨3890502,4149597⟩,
  ⟨3890436,4149534⟩,
  ⟨3890370,4149472⟩,
  ⟨3890304,4149410⟩,
  ⟨3890238,4149348⟩,
  ⟨3890171,4149286⟩,
  ⟨3890105,4149224⟩,
  ⟨3890039,4149162⟩,
  ⟨3889973,4149100⟩,
  ⟨3889907,4149038⟩,
  ⟨3889841,4148976⟩,
  ⟨3889775,4148914⟩,
  ⟨3889709,4148851⟩,
  ⟨3889643,4148789⟩,
  ⟨3889577,4148727⟩,
  ⟨3889511,4148665⟩,
  ⟨3889446,4148603⟩,
  ⟨3889380,4148541⟩,
  ⟨3889314,4148479⟩,
  ⟨3889248,4148417⟩,
  ⟨3889182,4148355⟩,
  ⟨3889116,4148293⟩,
  ⟨3889050,4148231⟩,
  ⟨3888984,4148169⟩
]

theorem screenA537900Block07360_07392 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07360 screenA537900Boundary07392 screenA537900Rows07360_07392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 7360 screenA537900Rows07360_07392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows07392_07424 : List CellEndpoint := [
  ⟨3888918,4148107⟩,
  ⟨3888852,4148045⟩,
  ⟨3888786,4147984⟩,
  ⟨3888721,4147922⟩,
  ⟨3888655,4147860⟩,
  ⟨3888589,4147798⟩,
  ⟨3888523,4147736⟩,
  ⟨3888457,4147674⟩,
  ⟨3888391,4147612⟩,
  ⟨3888325,4147550⟩,
  ⟨3888260,4147488⟩,
  ⟨3888194,4147426⟩,
  ⟨3888128,4147365⟩,
  ⟨3888062,4147303⟩,
  ⟨3887996,4147241⟩,
  ⟨3887931,4147179⟩,
  ⟨3887865,4147117⟩,
  ⟨3887799,4147055⟩,
  ⟨3887733,4146993⟩,
  ⟨3887668,4146932⟩,
  ⟨3887602,4146870⟩,
  ⟨3887536,4146808⟩,
  ⟨3887470,4146746⟩,
  ⟨3887405,4146684⟩,
  ⟨3887339,4146623⟩,
  ⟨3887273,4146561⟩,
  ⟨3887208,4146499⟩,
  ⟨3887142,4146437⟩,
  ⟨3887076,4146376⟩,
  ⟨3887011,4146314⟩,
  ⟨3886945,4146252⟩,
  ⟨3886879,4146190⟩
]

theorem screenA537900Block07392_07424 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07392 screenA537900Boundary07424 screenA537900Rows07392_07424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 7392 screenA537900Rows07392_07424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows07424_07456 : List CellEndpoint := [
  ⟨3886814,4146129⟩,
  ⟨3886748,4146067⟩,
  ⟨3886682,4146005⟩,
  ⟨3886617,4145944⟩,
  ⟨3886551,4145882⟩,
  ⟨3886485,4145820⟩,
  ⟨3886420,4145759⟩,
  ⟨3886354,4145697⟩,
  ⟨3886289,4145635⟩,
  ⟨3886223,4145574⟩,
  ⟨3886157,4145512⟩,
  ⟨3886092,4145450⟩,
  ⟨3886026,4145389⟩,
  ⟨3885961,4145327⟩,
  ⟨3885895,4145265⟩,
  ⟨3885830,4145204⟩,
  ⟨3885764,4145142⟩,
  ⟨3885699,4145081⟩,
  ⟨3885633,4145019⟩,
  ⟨3885568,4144957⟩,
  ⟨3885502,4144896⟩,
  ⟨3885437,4144834⟩,
  ⟨3885371,4144773⟩,
  ⟨3885306,4144711⟩,
  ⟨3885240,4144650⟩,
  ⟨3885175,4144588⟩,
  ⟨3885109,4144527⟩,
  ⟨3885044,4144465⟩,
  ⟨3884979,4144404⟩,
  ⟨3884913,4144342⟩,
  ⟨3884848,4144281⟩,
  ⟨3884782,4144219⟩
]

theorem screenA537900Block07424_07456 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07424 screenA537900Boundary07456 screenA537900Rows07424_07456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 7424 screenA537900Rows07424_07456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows07456_07488 : List CellEndpoint := [
  ⟨3884717,4144158⟩,
  ⟨3884651,4144096⟩,
  ⟨3884586,4144035⟩,
  ⟨3884521,4143973⟩,
  ⟨3884455,4143912⟩,
  ⟨3884390,4143850⟩,
  ⟨3884325,4143789⟩,
  ⟨3884259,4143727⟩,
  ⟨3884194,4143666⟩,
  ⟨3884128,4143605⟩,
  ⟨3884063,4143543⟩,
  ⟨3883998,4143482⟩,
  ⟨3883933,4143420⟩,
  ⟨3883867,4143359⟩,
  ⟨3883802,4143298⟩,
  ⟨3883737,4143236⟩,
  ⟨3883671,4143175⟩,
  ⟨3883606,4143114⟩,
  ⟨3883541,4143052⟩,
  ⟨3883475,4142991⟩,
  ⟨3883410,4142930⟩,
  ⟨3883345,4142868⟩,
  ⟨3883280,4142807⟩,
  ⟨3883215,4142746⟩,
  ⟨3883149,4142684⟩,
  ⟨3883084,4142623⟩,
  ⟨3883019,4142562⟩,
  ⟨3882954,4142500⟩,
  ⟨3882888,4142439⟩,
  ⟨3882823,4142378⟩,
  ⟨3882758,4142317⟩,
  ⟨3882693,4142255⟩
]

theorem screenA537900Block07456_07488 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07456 screenA537900Boundary07488 screenA537900Rows07456_07488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 7456 screenA537900Rows07456_07488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows07488_07520 : List CellEndpoint := [
  ⟨3882628,4142194⟩,
  ⟨3882563,4142133⟩,
  ⟨3882497,4142072⟩,
  ⟨3882432,4142010⟩,
  ⟨3882367,4141949⟩,
  ⟨3882302,4141888⟩,
  ⟨3882237,4141827⟩,
  ⟨3882172,4141766⟩,
  ⟨3882107,4141704⟩,
  ⟨3882042,4141643⟩,
  ⟨3881976,4141582⟩,
  ⟨3881911,4141521⟩,
  ⟨3881846,4141460⟩,
  ⟨3881781,4141399⟩,
  ⟨3881716,4141337⟩,
  ⟨3881651,4141276⟩,
  ⟨3881586,4141215⟩,
  ⟨3881521,4141154⟩,
  ⟨3881456,4141093⟩,
  ⟨3881391,4141032⟩,
  ⟨3881326,4140971⟩,
  ⟨3881261,4140910⟩,
  ⟨3881196,4140849⟩,
  ⟨3881131,4140788⟩,
  ⟨3881066,4140726⟩,
  ⟨3881001,4140665⟩,
  ⟨3880936,4140604⟩,
  ⟨3880871,4140543⟩,
  ⟨3880806,4140482⟩,
  ⟨3880741,4140421⟩,
  ⟨3880676,4140360⟩,
  ⟨3880611,4140299⟩
]

theorem screenA537900Block07488_07520 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07488 screenA537900Boundary07520 screenA537900Rows07488_07520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 7488 screenA537900Rows07488_07520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows07520_07552 : List CellEndpoint := [
  ⟨3880546,4140238⟩,
  ⟨3880481,4140177⟩,
  ⟨3880417,4140116⟩,
  ⟨3880352,4140055⟩,
  ⟨3880287,4139994⟩,
  ⟨3880222,4139933⟩,
  ⟨3880157,4139872⟩,
  ⟨3880092,4139811⟩,
  ⟨3880027,4139750⟩,
  ⟨3879962,4139689⟩,
  ⟨3879898,4139628⟩,
  ⟨3879833,4139568⟩,
  ⟨3879768,4139507⟩,
  ⟨3879703,4139446⟩,
  ⟨3879638,4139385⟩,
  ⟨3879573,4139324⟩,
  ⟨3879509,4139263⟩,
  ⟨3879444,4139202⟩,
  ⟨3879379,4139141⟩,
  ⟨3879314,4139080⟩,
  ⟨3879249,4139019⟩,
  ⟨3879185,4138959⟩,
  ⟨3879120,4138898⟩,
  ⟨3879055,4138837⟩,
  ⟨3878990,4138776⟩,
  ⟨3878926,4138715⟩,
  ⟨3878861,4138654⟩,
  ⟨3878796,4138594⟩,
  ⟨3878731,4138533⟩,
  ⟨3878667,4138472⟩,
  ⟨3878602,4138411⟩,
  ⟨3878537,4138350⟩
]

theorem screenA537900Block07520_07552 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07520 screenA537900Boundary07552 screenA537900Rows07520_07552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 7520 screenA537900Rows07520_07552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows07552_07584 : List CellEndpoint := [
  ⟨3878473,4138290⟩,
  ⟨3878408,4138229⟩,
  ⟨3878343,4138168⟩,
  ⟨3878279,4138107⟩,
  ⟨3878214,4138047⟩,
  ⟨3878149,4137986⟩,
  ⟨3878085,4137925⟩,
  ⟨3878020,4137864⟩,
  ⟨3877955,4137804⟩,
  ⟨3877891,4137743⟩,
  ⟨3877826,4137682⟩,
  ⟨3877762,4137622⟩,
  ⟨3877697,4137561⟩,
  ⟨3877632,4137500⟩,
  ⟨3877568,4137440⟩,
  ⟨3877503,4137379⟩,
  ⟨3877439,4137318⟩,
  ⟨3877374,4137258⟩,
  ⟨3877310,4137197⟩,
  ⟨3877245,4137136⟩,
  ⟨3877180,4137076⟩,
  ⟨3877116,4137015⟩,
  ⟨3877051,4136954⟩,
  ⟨3876987,4136894⟩,
  ⟨3876922,4136833⟩,
  ⟨3876858,4136773⟩,
  ⟨3876793,4136712⟩,
  ⟨3876729,4136651⟩,
  ⟨3876664,4136591⟩,
  ⟨3876600,4136530⟩,
  ⟨3876535,4136470⟩,
  ⟨3876471,4136409⟩
]

theorem screenA537900Block07552_07584 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07552 screenA537900Boundary07584 screenA537900Rows07552_07584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 7552 screenA537900Rows07552_07584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows07584_07616 : List CellEndpoint := [
  ⟨3876407,4136349⟩,
  ⟨3876342,4136288⟩,
  ⟨3876278,4136227⟩,
  ⟨3876213,4136167⟩,
  ⟨3876149,4136106⟩,
  ⟨3876084,4136046⟩,
  ⟨3876020,4135985⟩,
  ⟨3875956,4135925⟩,
  ⟨3875891,4135864⟩,
  ⟨3875827,4135804⟩,
  ⟨3875762,4135743⟩,
  ⟨3875698,4135683⟩,
  ⟨3875634,4135623⟩,
  ⟨3875569,4135562⟩,
  ⟨3875505,4135502⟩,
  ⟨3875441,4135441⟩,
  ⟨3875376,4135381⟩,
  ⟨3875312,4135320⟩,
  ⟨3875248,4135260⟩,
  ⟨3875183,4135200⟩,
  ⟨3875119,4135139⟩,
  ⟨3875055,4135079⟩,
  ⟨3874990,4135018⟩,
  ⟨3874926,4134958⟩,
  ⟨3874862,4134898⟩,
  ⟨3874798,4134837⟩,
  ⟨3874733,4134777⟩,
  ⟨3874669,4134717⟩,
  ⟨3874605,4134656⟩,
  ⟨3874541,4134596⟩,
  ⟨3874476,4134535⟩,
  ⟨3874412,4134475⟩
]

theorem screenA537900Block07584_07616 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07584 screenA537900Boundary07616 screenA537900Rows07584_07616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 7584 screenA537900Rows07584_07616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows07616_07648 : List CellEndpoint := [
  ⟨3874348,4134415⟩,
  ⟨3874284,4134355⟩,
  ⟨3874219,4134294⟩,
  ⟨3874155,4134234⟩,
  ⟨3874091,4134174⟩,
  ⟨3874027,4134113⟩,
  ⟨3873963,4134053⟩,
  ⟨3873899,4133993⟩,
  ⟨3873834,4133933⟩,
  ⟨3873770,4133872⟩,
  ⟨3873706,4133812⟩,
  ⟨3873642,4133752⟩,
  ⟨3873578,4133692⟩,
  ⟨3873514,4133631⟩,
  ⟨3873450,4133571⟩,
  ⟨3873385,4133511⟩,
  ⟨3873321,4133451⟩,
  ⟨3873257,4133391⟩,
  ⟨3873193,4133330⟩,
  ⟨3873129,4133270⟩,
  ⟨3873065,4133210⟩,
  ⟨3873001,4133150⟩,
  ⟨3872937,4133090⟩,
  ⟨3872873,4133029⟩,
  ⟨3872809,4132969⟩,
  ⟨3872745,4132909⟩,
  ⟨3872681,4132849⟩,
  ⟨3872617,4132789⟩,
  ⟨3872553,4132729⟩,
  ⟨3872489,4132669⟩,
  ⟨3872425,4132609⟩,
  ⟨3872361,4132548⟩
]

theorem screenA537900Block07616_07648 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07616 screenA537900Boundary07648 screenA537900Rows07616_07648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 7616 screenA537900Rows07616_07648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows07648_07680 : List CellEndpoint := [
  ⟨3872297,4132488⟩,
  ⟨3872233,4132428⟩,
  ⟨3872169,4132368⟩,
  ⟨3872105,4132308⟩,
  ⟨3872041,4132248⟩,
  ⟨3871977,4132188⟩,
  ⟨3871913,4132128⟩,
  ⟨3871849,4132068⟩,
  ⟨3871785,4132008⟩,
  ⟨3871721,4131948⟩,
  ⟨3871657,4131888⟩,
  ⟨3871593,4131828⟩,
  ⟨3871529,4131768⟩,
  ⟨3871465,4131708⟩,
  ⟨3871402,4131648⟩,
  ⟨3871338,4131588⟩,
  ⟨3871274,4131528⟩,
  ⟨3871210,4131468⟩,
  ⟨3871146,4131408⟩,
  ⟨3871082,4131348⟩,
  ⟨3871018,4131288⟩,
  ⟨3870955,4131228⟩,
  ⟨3870891,4131168⟩,
  ⟨3870827,4131108⟩,
  ⟨3870763,4131048⟩,
  ⟨3870699,4130988⟩,
  ⟨3870635,4130928⟩,
  ⟨3870572,4130869⟩,
  ⟨3870508,4130809⟩,
  ⟨3870444,4130749⟩,
  ⟨3870380,4130689⟩,
  ⟨3870317,4130629⟩
]

theorem screenA537900Block07648_07680 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07648 screenA537900Boundary07680 screenA537900Rows07648_07680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 7648 screenA537900Rows07648_07680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows07168_07232 : List CellEndpoint := screenA537900Rows07168_07200++screenA537900Rows07200_07232
theorem screenA537900Block07168_07232 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07168 screenA537900Boundary07232 screenA537900Rows07168_07232 :=
  screenA537900Block07168_07200.append screenA537900Block07200_07232

def screenA537900Rows07232_07296 : List CellEndpoint := screenA537900Rows07232_07264++screenA537900Rows07264_07296
theorem screenA537900Block07232_07296 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07232 screenA537900Boundary07296 screenA537900Rows07232_07296 :=
  screenA537900Block07232_07264.append screenA537900Block07264_07296

def screenA537900Rows07168_07296 : List CellEndpoint := screenA537900Rows07168_07232++screenA537900Rows07232_07296
theorem screenA537900Block07168_07296 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07168 screenA537900Boundary07296 screenA537900Rows07168_07296 :=
  screenA537900Block07168_07232.append screenA537900Block07232_07296

def screenA537900Rows07296_07360 : List CellEndpoint := screenA537900Rows07296_07328++screenA537900Rows07328_07360
theorem screenA537900Block07296_07360 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07296 screenA537900Boundary07360 screenA537900Rows07296_07360 :=
  screenA537900Block07296_07328.append screenA537900Block07328_07360

def screenA537900Rows07360_07424 : List CellEndpoint := screenA537900Rows07360_07392++screenA537900Rows07392_07424
theorem screenA537900Block07360_07424 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07360 screenA537900Boundary07424 screenA537900Rows07360_07424 :=
  screenA537900Block07360_07392.append screenA537900Block07392_07424

def screenA537900Rows07296_07424 : List CellEndpoint := screenA537900Rows07296_07360++screenA537900Rows07360_07424
theorem screenA537900Block07296_07424 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07296 screenA537900Boundary07424 screenA537900Rows07296_07424 :=
  screenA537900Block07296_07360.append screenA537900Block07360_07424

def screenA537900Rows07168_07424 : List CellEndpoint := screenA537900Rows07168_07296++screenA537900Rows07296_07424
theorem screenA537900Block07168_07424 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07168 screenA537900Boundary07424 screenA537900Rows07168_07424 :=
  screenA537900Block07168_07296.append screenA537900Block07296_07424

def screenA537900Rows07424_07488 : List CellEndpoint := screenA537900Rows07424_07456++screenA537900Rows07456_07488
theorem screenA537900Block07424_07488 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07424 screenA537900Boundary07488 screenA537900Rows07424_07488 :=
  screenA537900Block07424_07456.append screenA537900Block07456_07488

def screenA537900Rows07488_07552 : List CellEndpoint := screenA537900Rows07488_07520++screenA537900Rows07520_07552
theorem screenA537900Block07488_07552 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07488 screenA537900Boundary07552 screenA537900Rows07488_07552 :=
  screenA537900Block07488_07520.append screenA537900Block07520_07552

def screenA537900Rows07424_07552 : List CellEndpoint := screenA537900Rows07424_07488++screenA537900Rows07488_07552
theorem screenA537900Block07424_07552 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07424 screenA537900Boundary07552 screenA537900Rows07424_07552 :=
  screenA537900Block07424_07488.append screenA537900Block07488_07552

def screenA537900Rows07552_07616 : List CellEndpoint := screenA537900Rows07552_07584++screenA537900Rows07584_07616
theorem screenA537900Block07552_07616 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07552 screenA537900Boundary07616 screenA537900Rows07552_07616 :=
  screenA537900Block07552_07584.append screenA537900Block07584_07616

def screenA537900Rows07616_07680 : List CellEndpoint := screenA537900Rows07616_07648++screenA537900Rows07648_07680
theorem screenA537900Block07616_07680 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07616 screenA537900Boundary07680 screenA537900Rows07616_07680 :=
  screenA537900Block07616_07648.append screenA537900Block07648_07680

def screenA537900Rows07552_07680 : List CellEndpoint := screenA537900Rows07552_07616++screenA537900Rows07616_07680
theorem screenA537900Block07552_07680 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07552 screenA537900Boundary07680 screenA537900Rows07552_07680 :=
  screenA537900Block07552_07616.append screenA537900Block07616_07680

def screenA537900Rows07424_07680 : List CellEndpoint := screenA537900Rows07424_07552++screenA537900Rows07552_07680
theorem screenA537900Block07424_07680 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07424 screenA537900Boundary07680 screenA537900Rows07424_07680 :=
  screenA537900Block07424_07552.append screenA537900Block07552_07680

def screenA537900Rows07168_07680 : List CellEndpoint := screenA537900Rows07168_07424++screenA537900Rows07424_07680
theorem screenA537900Block07168_07680 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07168 screenA537900Boundary07680 screenA537900Rows07168_07680 :=
  screenA537900Block07168_07424.append screenA537900Block07424_07680

end V8.RealModel.ScreenGrid
