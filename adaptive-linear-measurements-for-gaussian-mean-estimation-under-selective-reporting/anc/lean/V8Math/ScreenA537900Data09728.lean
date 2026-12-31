import V8Math.ScreenA537900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA537900Rows09728_09760 : List CellEndpoint := [
  ⟨3752381,4020562⟩,
  ⟨3752329,4020514⟩,
  ⟨3752276,4020465⟩,
  ⟨3752224,4020417⟩,
  ⟨3752172,4020368⟩,
  ⟨3752120,4020320⟩,
  ⟨3752067,4020272⟩,
  ⟨3752015,4020223⟩,
  ⟨3751963,4020175⟩,
  ⟨3751911,4020126⟩,
  ⟨3751858,4020078⟩,
  ⟨3751806,4020030⟩,
  ⟨3751754,4019981⟩,
  ⟨3751702,4019933⟩,
  ⟨3751649,4019885⟩,
  ⟨3751597,4019836⟩,
  ⟨3751545,4019788⟩,
  ⟨3751493,4019740⟩,
  ⟨3751441,4019691⟩,
  ⟨3751388,4019643⟩,
  ⟨3751336,4019594⟩,
  ⟨3751284,4019546⟩,
  ⟨3751232,4019498⟩,
  ⟨3751180,4019449⟩,
  ⟨3751128,4019401⟩,
  ⟨3751075,4019353⟩,
  ⟨3751023,4019305⟩,
  ⟨3750971,4019256⟩,
  ⟨3750919,4019208⟩,
  ⟨3750867,4019160⟩,
  ⟨3750815,4019111⟩,
  ⟨3750762,4019063⟩
]

theorem screenA537900Block09728_09760 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09728 screenA537900Boundary09760 screenA537900Rows09728_09760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 9728 screenA537900Rows09728_09760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows09760_09792 : List CellEndpoint := [
  ⟨3750710,4019015⟩,
  ⟨3750658,4018966⟩,
  ⟨3750606,4018918⟩,
  ⟨3750554,4018870⟩,
  ⟨3750502,4018822⟩,
  ⟨3750450,4018773⟩,
  ⟨3750398,4018725⟩,
  ⟨3750346,4018677⟩,
  ⟨3750293,4018629⟩,
  ⟨3750241,4018580⟩,
  ⟨3750189,4018532⟩,
  ⟨3750137,4018484⟩,
  ⟨3750085,4018436⟩,
  ⟨3750033,4018387⟩,
  ⟨3749981,4018339⟩,
  ⟨3749929,4018291⟩,
  ⟨3749877,4018243⟩,
  ⟨3749825,4018194⟩,
  ⟨3749773,4018146⟩,
  ⟨3749721,4018098⟩,
  ⟨3749669,4018050⟩,
  ⟨3749617,4018002⟩,
  ⟨3749565,4017953⟩,
  ⟨3749513,4017905⟩,
  ⟨3749461,4017857⟩,
  ⟨3749409,4017809⟩,
  ⟨3749356,4017761⟩,
  ⟨3749304,4017713⟩,
  ⟨3749252,4017664⟩,
  ⟨3749200,4017616⟩,
  ⟨3749148,4017568⟩,
  ⟨3749096,4017520⟩
]

theorem screenA537900Block09760_09792 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09760 screenA537900Boundary09792 screenA537900Rows09760_09792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 9760 screenA537900Rows09760_09792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows09792_09824 : List CellEndpoint := [
  ⟨3749044,4017472⟩,
  ⟨3748992,4017424⟩,
  ⟨3748940,4017376⟩,
  ⟨3748888,4017327⟩,
  ⟨3748837,4017279⟩,
  ⟨3748785,4017231⟩,
  ⟨3748733,4017183⟩,
  ⟨3748681,4017135⟩,
  ⟨3748629,4017087⟩,
  ⟨3748577,4017039⟩,
  ⟨3748525,4016991⟩,
  ⟨3748473,4016942⟩,
  ⟨3748421,4016894⟩,
  ⟨3748369,4016846⟩,
  ⟨3748317,4016798⟩,
  ⟨3748265,4016750⟩,
  ⟨3748213,4016702⟩,
  ⟨3748161,4016654⟩,
  ⟨3748109,4016606⟩,
  ⟨3748057,4016558⟩,
  ⟨3748005,4016510⟩,
  ⟨3747953,4016462⟩,
  ⟨3747902,4016414⟩,
  ⟨3747850,4016366⟩,
  ⟨3747798,4016318⟩,
  ⟨3747746,4016270⟩,
  ⟨3747694,4016221⟩,
  ⟨3747642,4016173⟩,
  ⟨3747590,4016125⟩,
  ⟨3747538,4016077⟩,
  ⟨3747486,4016029⟩,
  ⟨3747435,4015981⟩
]

theorem screenA537900Block09792_09824 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09792 screenA537900Boundary09824 screenA537900Rows09792_09824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 9792 screenA537900Rows09792_09824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows09824_09856 : List CellEndpoint := [
  ⟨3747383,4015933⟩,
  ⟨3747331,4015885⟩,
  ⟨3747279,4015837⟩,
  ⟨3747227,4015789⟩,
  ⟨3747175,4015741⟩,
  ⟨3747123,4015693⟩,
  ⟨3747072,4015645⟩,
  ⟨3747020,4015597⟩,
  ⟨3746968,4015549⟩,
  ⟨3746916,4015501⟩,
  ⟨3746864,4015454⟩,
  ⟨3746813,4015406⟩,
  ⟨3746761,4015358⟩,
  ⟨3746709,4015310⟩,
  ⟨3746657,4015262⟩,
  ⟨3746605,4015214⟩,
  ⟨3746554,4015166⟩,
  ⟨3746502,4015118⟩,
  ⟨3746450,4015070⟩,
  ⟨3746398,4015022⟩,
  ⟨3746346,4014974⟩,
  ⟨3746295,4014926⟩,
  ⟨3746243,4014878⟩,
  ⟨3746191,4014830⟩,
  ⟨3746139,4014782⟩,
  ⟨3746088,4014735⟩,
  ⟨3746036,4014687⟩,
  ⟨3745984,4014639⟩,
  ⟨3745932,4014591⟩,
  ⟨3745881,4014543⟩,
  ⟨3745829,4014495⟩,
  ⟨3745777,4014447⟩
]

theorem screenA537900Block09824_09856 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09824 screenA537900Boundary09856 screenA537900Rows09824_09856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 9824 screenA537900Rows09824_09856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows09856_09888 : List CellEndpoint := [
  ⟨3745725,4014399⟩,
  ⟨3745674,4014352⟩,
  ⟨3745622,4014304⟩,
  ⟨3745570,4014256⟩,
  ⟨3745519,4014208⟩,
  ⟨3745467,4014160⟩,
  ⟨3745415,4014112⟩,
  ⟨3745364,4014064⟩,
  ⟨3745312,4014017⟩,
  ⟨3745260,4013969⟩,
  ⟨3745208,4013921⟩,
  ⟨3745157,4013873⟩,
  ⟨3745105,4013825⟩,
  ⟨3745053,4013778⟩,
  ⟨3745002,4013730⟩,
  ⟨3744950,4013682⟩,
  ⟨3744899,4013634⟩,
  ⟨3744847,4013586⟩,
  ⟨3744795,4013539⟩,
  ⟨3744744,4013491⟩,
  ⟨3744692,4013443⟩,
  ⟨3744640,4013395⟩,
  ⟨3744589,4013347⟩,
  ⟨3744537,4013300⟩,
  ⟨3744485,4013252⟩,
  ⟨3744434,4013204⟩,
  ⟨3744382,4013156⟩,
  ⟨3744331,4013109⟩,
  ⟨3744279,4013061⟩,
  ⟨3744227,4013013⟩,
  ⟨3744176,4012965⟩,
  ⟨3744124,4012918⟩
]

theorem screenA537900Block09856_09888 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09856 screenA537900Boundary09888 screenA537900Rows09856_09888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 9856 screenA537900Rows09856_09888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows09888_09920 : List CellEndpoint := [
  ⟨3744073,4012870⟩,
  ⟨3744021,4012822⟩,
  ⟨3743970,4012774⟩,
  ⟨3743918,4012727⟩,
  ⟨3743866,4012679⟩,
  ⟨3743815,4012631⟩,
  ⟨3743763,4012584⟩,
  ⟨3743712,4012536⟩,
  ⟨3743660,4012488⟩,
  ⟨3743609,4012441⟩,
  ⟨3743557,4012393⟩,
  ⟨3743506,4012345⟩,
  ⟨3743454,4012297⟩,
  ⟨3743403,4012250⟩,
  ⟨3743351,4012202⟩,
  ⟨3743299,4012154⟩,
  ⟨3743248,4012107⟩,
  ⟨3743196,4012059⟩,
  ⟨3743145,4012011⟩,
  ⟨3743093,4011964⟩,
  ⟨3743042,4011916⟩,
  ⟨3742990,4011869⟩,
  ⟨3742939,4011821⟩,
  ⟨3742887,4011773⟩,
  ⟨3742836,4011726⟩,
  ⟨3742784,4011678⟩,
  ⟨3742733,4011630⟩,
  ⟨3742682,4011583⟩,
  ⟨3742630,4011535⟩,
  ⟨3742579,4011488⟩,
  ⟨3742527,4011440⟩,
  ⟨3742476,4011392⟩
]

theorem screenA537900Block09888_09920 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09888 screenA537900Boundary09920 screenA537900Rows09888_09920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 9888 screenA537900Rows09888_09920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows09920_09952 : List CellEndpoint := [
  ⟨3742424,4011345⟩,
  ⟨3742373,4011297⟩,
  ⟨3742321,4011250⟩,
  ⟨3742270,4011202⟩,
  ⟨3742219,4011154⟩,
  ⟨3742167,4011107⟩,
  ⟨3742116,4011059⟩,
  ⟨3742064,4011012⟩,
  ⟨3742013,4010964⟩,
  ⟨3741961,4010917⟩,
  ⟨3741910,4010869⟩,
  ⟨3741859,4010822⟩,
  ⟨3741807,4010774⟩,
  ⟨3741756,4010726⟩,
  ⟨3741704,4010679⟩,
  ⟨3741653,4010631⟩,
  ⟨3741602,4010584⟩,
  ⟨3741550,4010536⟩,
  ⟨3741499,4010489⟩,
  ⟨3741447,4010441⟩,
  ⟨3741396,4010394⟩,
  ⟨3741345,4010346⟩,
  ⟨3741293,4010299⟩,
  ⟨3741242,4010251⟩,
  ⟨3741191,4010204⟩,
  ⟨3741139,4010156⟩,
  ⟨3741088,4010109⟩,
  ⟨3741037,4010061⟩,
  ⟨3740985,4010014⟩,
  ⟨3740934,4009966⟩,
  ⟨3740883,4009919⟩,
  ⟨3740831,4009872⟩
]

theorem screenA537900Block09920_09952 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09920 screenA537900Boundary09952 screenA537900Rows09920_09952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 9920 screenA537900Rows09920_09952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows09952_09984 : List CellEndpoint := [
  ⟨3740780,4009824⟩,
  ⟨3740729,4009777⟩,
  ⟨3740677,4009729⟩,
  ⟨3740626,4009682⟩,
  ⟨3740575,4009634⟩,
  ⟨3740524,4009587⟩,
  ⟨3740472,4009539⟩,
  ⟨3740421,4009492⟩,
  ⟨3740370,4009445⟩,
  ⟨3740318,4009397⟩,
  ⟨3740267,4009350⟩,
  ⟨3740216,4009302⟩,
  ⟨3740165,4009255⟩,
  ⟨3740113,4009208⟩,
  ⟨3740062,4009160⟩,
  ⟨3740011,4009113⟩,
  ⟨3739960,4009065⟩,
  ⟨3739908,4009018⟩,
  ⟨3739857,4008971⟩,
  ⟨3739806,4008923⟩,
  ⟨3739755,4008876⟩,
  ⟨3739704,4008829⟩,
  ⟨3739652,4008781⟩,
  ⟨3739601,4008734⟩,
  ⟨3739550,4008686⟩,
  ⟨3739499,4008639⟩,
  ⟨3739447,4008592⟩,
  ⟨3739396,4008544⟩,
  ⟨3739345,4008497⟩,
  ⟨3739294,4008450⟩,
  ⟨3739243,4008402⟩,
  ⟨3739192,4008355⟩
]

theorem screenA537900Block09952_09984 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09952 screenA537900Boundary09984 screenA537900Rows09952_09984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 9952 screenA537900Rows09952_09984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows09984_10016 : List CellEndpoint := [
  ⟨3739140,4008308⟩,
  ⟨3739089,4008260⟩,
  ⟨3739038,4008213⟩,
  ⟨3738987,4008166⟩,
  ⟨3738936,4008119⟩,
  ⟨3738885,4008071⟩,
  ⟨3738833,4008024⟩,
  ⟨3738782,4007977⟩,
  ⟨3738731,4007929⟩,
  ⟨3738680,4007882⟩,
  ⟨3738629,4007835⟩,
  ⟨3738578,4007788⟩,
  ⟨3738527,4007740⟩,
  ⟨3738475,4007693⟩,
  ⟨3738424,4007646⟩,
  ⟨3738373,4007598⟩,
  ⟨3738322,4007551⟩,
  ⟨3738271,4007504⟩,
  ⟨3738220,4007457⟩,
  ⟨3738169,4007409⟩,
  ⟨3738118,4007362⟩,
  ⟨3738067,4007315⟩,
  ⟨3738016,4007268⟩,
  ⟨3737964,4007221⟩,
  ⟨3737913,4007173⟩,
  ⟨3737862,4007126⟩,
  ⟨3737811,4007079⟩,
  ⟨3737760,4007032⟩,
  ⟨3737709,4006985⟩,
  ⟨3737658,4006937⟩,
  ⟨3737607,4006890⟩,
  ⟨3737556,4006843⟩
]

theorem screenA537900Block09984_10016 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09984 screenA537900Boundary10016 screenA537900Rows09984_10016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 9984 screenA537900Rows09984_10016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows10016_10048 : List CellEndpoint := [
  ⟨3737505,4006796⟩,
  ⟨3737454,4006749⟩,
  ⟨3737403,4006701⟩,
  ⟨3737352,4006654⟩,
  ⟨3737301,4006607⟩,
  ⟨3737250,4006560⟩,
  ⟨3737199,4006513⟩,
  ⟨3737148,4006466⟩,
  ⟨3737097,4006418⟩,
  ⟨3737046,4006371⟩,
  ⟨3736995,4006324⟩,
  ⟨3736944,4006277⟩,
  ⟨3736893,4006230⟩,
  ⟨3736842,4006183⟩,
  ⟨3736791,4006136⟩,
  ⟨3736740,4006088⟩,
  ⟨3736689,4006041⟩,
  ⟨3736638,4005994⟩,
  ⟨3736587,4005947⟩,
  ⟨3736536,4005900⟩,
  ⟨3736485,4005853⟩,
  ⟨3736434,4005806⟩,
  ⟨3736383,4005759⟩,
  ⟨3736332,4005712⟩,
  ⟨3736281,4005665⟩,
  ⟨3736230,4005618⟩,
  ⟨3736179,4005570⟩,
  ⟨3736128,4005523⟩,
  ⟨3736077,4005476⟩,
  ⟨3736026,4005429⟩,
  ⟨3735975,4005382⟩,
  ⟨3735924,4005335⟩
]

theorem screenA537900Block10016_10048 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10016 screenA537900Boundary10048 screenA537900Rows10016_10048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 10016 screenA537900Rows10016_10048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows10048_10080 : List CellEndpoint := [
  ⟨3735874,4005288⟩,
  ⟨3735823,4005241⟩,
  ⟨3735772,4005194⟩,
  ⟨3735721,4005147⟩,
  ⟨3735670,4005100⟩,
  ⟨3735619,4005053⟩,
  ⟨3735568,4005006⟩,
  ⟨3735517,4004959⟩,
  ⟨3735466,4004912⟩,
  ⟨3735415,4004865⟩,
  ⟨3735365,4004818⟩,
  ⟨3735314,4004771⟩,
  ⟨3735263,4004724⟩,
  ⟨3735212,4004677⟩,
  ⟨3735161,4004630⟩,
  ⟨3735110,4004583⟩,
  ⟨3735059,4004536⟩,
  ⟨3735009,4004489⟩,
  ⟨3734958,4004442⟩,
  ⟨3734907,4004395⟩,
  ⟨3734856,4004348⟩,
  ⟨3734805,4004301⟩,
  ⟨3734754,4004254⟩,
  ⟨3734704,4004207⟩,
  ⟨3734653,4004160⟩,
  ⟨3734602,4004113⟩,
  ⟨3734551,4004066⟩,
  ⟨3734500,4004019⟩,
  ⟨3734450,4003972⟩,
  ⟨3734399,4003925⟩,
  ⟨3734348,4003879⟩,
  ⟨3734297,4003832⟩
]

theorem screenA537900Block10048_10080 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10048 screenA537900Boundary10080 screenA537900Rows10048_10080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 10048 screenA537900Rows10048_10080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows10080_10112 : List CellEndpoint := [
  ⟨3734246,4003785⟩,
  ⟨3734196,4003738⟩,
  ⟨3734145,4003691⟩,
  ⟨3734094,4003644⟩,
  ⟨3734043,4003597⟩,
  ⟨3733993,4003550⟩,
  ⟨3733942,4003503⟩,
  ⟨3733891,4003456⟩,
  ⟨3733840,4003409⟩,
  ⟨3733790,4003363⟩,
  ⟨3733739,4003316⟩,
  ⟨3733688,4003269⟩,
  ⟨3733637,4003222⟩,
  ⟨3733587,4003175⟩,
  ⟨3733536,4003128⟩,
  ⟨3733485,4003081⟩,
  ⟨3733435,4003035⟩,
  ⟨3733384,4002988⟩,
  ⟨3733333,4002941⟩,
  ⟨3733282,4002894⟩,
  ⟨3733232,4002847⟩,
  ⟨3733181,4002800⟩,
  ⟨3733130,4002754⟩,
  ⟨3733080,4002707⟩,
  ⟨3733029,4002660⟩,
  ⟨3732978,4002613⟩,
  ⟨3732928,4002566⟩,
  ⟨3732877,4002519⟩,
  ⟨3732826,4002473⟩,
  ⟨3732776,4002426⟩,
  ⟨3732725,4002379⟩,
  ⟨3732674,4002332⟩
]

theorem screenA537900Block10080_10112 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10080 screenA537900Boundary10112 screenA537900Rows10080_10112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 10080 screenA537900Rows10080_10112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows10112_10144 : List CellEndpoint := [
  ⟨3732624,4002286⟩,
  ⟨3732573,4002239⟩,
  ⟨3732522,4002192⟩,
  ⟨3732472,4002145⟩,
  ⟨3732421,4002098⟩,
  ⟨3732371,4002052⟩,
  ⟨3732320,4002005⟩,
  ⟨3732269,4001958⟩,
  ⟨3732219,4001911⟩,
  ⟨3732168,4001865⟩,
  ⟨3732117,4001818⟩,
  ⟨3732067,4001771⟩,
  ⟨3732016,4001724⟩,
  ⟨3731966,4001678⟩,
  ⟨3731915,4001631⟩,
  ⟨3731865,4001584⟩,
  ⟨3731814,4001538⟩,
  ⟨3731763,4001491⟩,
  ⟨3731713,4001444⟩,
  ⟨3731662,4001397⟩,
  ⟨3731612,4001351⟩,
  ⟨3731561,4001304⟩,
  ⟨3731510,4001257⟩,
  ⟨3731460,4001211⟩,
  ⟨3731409,4001164⟩,
  ⟨3731359,4001117⟩,
  ⟨3731308,4001071⟩,
  ⟨3731258,4001024⟩,
  ⟨3731207,4000977⟩,
  ⟨3731157,4000931⟩,
  ⟨3731106,4000884⟩,
  ⟨3731056,4000837⟩
]

theorem screenA537900Block10112_10144 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10112 screenA537900Boundary10144 screenA537900Rows10112_10144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 10112 screenA537900Rows10112_10144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows10144_10176 : List CellEndpoint := [
  ⟨3731005,4000791⟩,
  ⟨3730955,4000744⟩,
  ⟨3730904,4000697⟩,
  ⟨3730854,4000651⟩,
  ⟨3730803,4000604⟩,
  ⟨3730753,4000557⟩,
  ⟨3730702,4000511⟩,
  ⟨3730652,4000464⟩,
  ⟨3730601,4000418⟩,
  ⟨3730551,4000371⟩,
  ⟨3730500,4000324⟩,
  ⟨3730450,4000278⟩,
  ⟨3730399,4000231⟩,
  ⟨3730349,4000184⟩,
  ⟨3730298,4000138⟩,
  ⟨3730248,4000091⟩,
  ⟨3730197,4000045⟩,
  ⟨3730147,3999998⟩,
  ⟨3730096,3999952⟩,
  ⟨3730046,3999905⟩,
  ⟨3729995,3999858⟩,
  ⟨3729945,3999812⟩,
  ⟨3729895,3999765⟩,
  ⟨3729844,3999719⟩,
  ⟨3729794,3999672⟩,
  ⟨3729743,3999626⟩,
  ⟨3729693,3999579⟩,
  ⟨3729643,3999533⟩,
  ⟨3729592,3999486⟩,
  ⟨3729542,3999439⟩,
  ⟨3729491,3999393⟩,
  ⟨3729441,3999346⟩
]

theorem screenA537900Block10144_10176 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10144 screenA537900Boundary10176 screenA537900Rows10144_10176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 10144 screenA537900Rows10144_10176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows10176_10208 : List CellEndpoint := [
  ⟨3729390,3999300⟩,
  ⟨3729340,3999253⟩,
  ⟨3729290,3999207⟩,
  ⟨3729239,3999160⟩,
  ⟨3729189,3999114⟩,
  ⟨3729139,3999067⟩,
  ⟨3729088,3999021⟩,
  ⟨3729038,3998974⟩,
  ⟨3728987,3998928⟩,
  ⟨3728937,3998881⟩,
  ⟨3728887,3998835⟩,
  ⟨3728836,3998788⟩,
  ⟨3728786,3998742⟩,
  ⟨3728736,3998695⟩,
  ⟨3728685,3998649⟩,
  ⟨3728635,3998603⟩,
  ⟨3728585,3998556⟩,
  ⟨3728534,3998510⟩,
  ⟨3728484,3998463⟩,
  ⟨3728434,3998417⟩,
  ⟨3728383,3998370⟩,
  ⟨3728333,3998324⟩,
  ⟨3728283,3998277⟩,
  ⟨3728233,3998231⟩,
  ⟨3728182,3998185⟩,
  ⟨3728132,3998138⟩,
  ⟨3728082,3998092⟩,
  ⟨3728031,3998045⟩,
  ⟨3727981,3997999⟩,
  ⟨3727931,3997953⟩,
  ⟨3727881,3997906⟩,
  ⟨3727830,3997860⟩
]

theorem screenA537900Block10176_10208 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10176 screenA537900Boundary10208 screenA537900Rows10176_10208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 10176 screenA537900Rows10176_10208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows10208_10240 : List CellEndpoint := [
  ⟨3727780,3997813⟩,
  ⟨3727730,3997767⟩,
  ⟨3727680,3997721⟩,
  ⟨3727629,3997674⟩,
  ⟨3727579,3997628⟩,
  ⟨3727529,3997581⟩,
  ⟨3727479,3997535⟩,
  ⟨3727428,3997489⟩,
  ⟨3727378,3997442⟩,
  ⟨3727328,3997396⟩,
  ⟨3727278,3997350⟩,
  ⟨3727227,3997303⟩,
  ⟨3727177,3997257⟩,
  ⟨3727127,3997211⟩,
  ⟨3727077,3997164⟩,
  ⟨3727027,3997118⟩,
  ⟨3726976,3997072⟩,
  ⟨3726926,3997025⟩,
  ⟨3726876,3996979⟩,
  ⟨3726826,3996933⟩,
  ⟨3726776,3996886⟩,
  ⟨3726725,3996840⟩,
  ⟨3726675,3996794⟩,
  ⟨3726625,3996747⟩,
  ⟨3726575,3996701⟩,
  ⟨3726525,3996655⟩,
  ⟨3726475,3996609⟩,
  ⟨3726424,3996562⟩,
  ⟨3726374,3996516⟩,
  ⟨3726324,3996470⟩,
  ⟨3726274,3996424⟩,
  ⟨3726224,3996377⟩
]

theorem screenA537900Block10208_10240 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10208 screenA537900Boundary10240 screenA537900Rows10208_10240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 10208 screenA537900Rows10208_10240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows09728_09792 : List CellEndpoint := screenA537900Rows09728_09760++screenA537900Rows09760_09792
theorem screenA537900Block09728_09792 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09728 screenA537900Boundary09792 screenA537900Rows09728_09792 :=
  screenA537900Block09728_09760.append screenA537900Block09760_09792

def screenA537900Rows09792_09856 : List CellEndpoint := screenA537900Rows09792_09824++screenA537900Rows09824_09856
theorem screenA537900Block09792_09856 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09792 screenA537900Boundary09856 screenA537900Rows09792_09856 :=
  screenA537900Block09792_09824.append screenA537900Block09824_09856

def screenA537900Rows09728_09856 : List CellEndpoint := screenA537900Rows09728_09792++screenA537900Rows09792_09856
theorem screenA537900Block09728_09856 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09728 screenA537900Boundary09856 screenA537900Rows09728_09856 :=
  screenA537900Block09728_09792.append screenA537900Block09792_09856

def screenA537900Rows09856_09920 : List CellEndpoint := screenA537900Rows09856_09888++screenA537900Rows09888_09920
theorem screenA537900Block09856_09920 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09856 screenA537900Boundary09920 screenA537900Rows09856_09920 :=
  screenA537900Block09856_09888.append screenA537900Block09888_09920

def screenA537900Rows09920_09984 : List CellEndpoint := screenA537900Rows09920_09952++screenA537900Rows09952_09984
theorem screenA537900Block09920_09984 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09920 screenA537900Boundary09984 screenA537900Rows09920_09984 :=
  screenA537900Block09920_09952.append screenA537900Block09952_09984

def screenA537900Rows09856_09984 : List CellEndpoint := screenA537900Rows09856_09920++screenA537900Rows09920_09984
theorem screenA537900Block09856_09984 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09856 screenA537900Boundary09984 screenA537900Rows09856_09984 :=
  screenA537900Block09856_09920.append screenA537900Block09920_09984

def screenA537900Rows09728_09984 : List CellEndpoint := screenA537900Rows09728_09856++screenA537900Rows09856_09984
theorem screenA537900Block09728_09984 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09728 screenA537900Boundary09984 screenA537900Rows09728_09984 :=
  screenA537900Block09728_09856.append screenA537900Block09856_09984

def screenA537900Rows09984_10048 : List CellEndpoint := screenA537900Rows09984_10016++screenA537900Rows10016_10048
theorem screenA537900Block09984_10048 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09984 screenA537900Boundary10048 screenA537900Rows09984_10048 :=
  screenA537900Block09984_10016.append screenA537900Block10016_10048

def screenA537900Rows10048_10112 : List CellEndpoint := screenA537900Rows10048_10080++screenA537900Rows10080_10112
theorem screenA537900Block10048_10112 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10048 screenA537900Boundary10112 screenA537900Rows10048_10112 :=
  screenA537900Block10048_10080.append screenA537900Block10080_10112

def screenA537900Rows09984_10112 : List CellEndpoint := screenA537900Rows09984_10048++screenA537900Rows10048_10112
theorem screenA537900Block09984_10112 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09984 screenA537900Boundary10112 screenA537900Rows09984_10112 :=
  screenA537900Block09984_10048.append screenA537900Block10048_10112

def screenA537900Rows10112_10176 : List CellEndpoint := screenA537900Rows10112_10144++screenA537900Rows10144_10176
theorem screenA537900Block10112_10176 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10112 screenA537900Boundary10176 screenA537900Rows10112_10176 :=
  screenA537900Block10112_10144.append screenA537900Block10144_10176

def screenA537900Rows10176_10240 : List CellEndpoint := screenA537900Rows10176_10208++screenA537900Rows10208_10240
theorem screenA537900Block10176_10240 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10176 screenA537900Boundary10240 screenA537900Rows10176_10240 :=
  screenA537900Block10176_10208.append screenA537900Block10208_10240

def screenA537900Rows10112_10240 : List CellEndpoint := screenA537900Rows10112_10176++screenA537900Rows10176_10240
theorem screenA537900Block10112_10240 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10112 screenA537900Boundary10240 screenA537900Rows10112_10240 :=
  screenA537900Block10112_10176.append screenA537900Block10176_10240

def screenA537900Rows09984_10240 : List CellEndpoint := screenA537900Rows09984_10112++screenA537900Rows10112_10240
theorem screenA537900Block09984_10240 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09984 screenA537900Boundary10240 screenA537900Rows09984_10240 :=
  screenA537900Block09984_10112.append screenA537900Block10112_10240

def screenA537900Rows09728_10240 : List CellEndpoint := screenA537900Rows09728_09984++screenA537900Rows09984_10240
theorem screenA537900Block09728_10240 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09728 screenA537900Boundary10240 screenA537900Rows09728_10240 :=
  screenA537900Block09728_09984.append screenA537900Block09984_10240

end V8.RealModel.ScreenGrid
