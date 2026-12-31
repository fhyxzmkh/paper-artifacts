import V8Math.ScreenA111900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA111900Rows03584_03616 : List CellEndpoint := [
  ⟨3835312,4097426⟩,
  ⟨3835175,4097297⟩,
  ⟨3835038,4097168⟩,
  ⟨3834901,4097039⟩,
  ⟨3834764,4096910⟩,
  ⟨3834627,4096781⟩,
  ⟨3834490,4096652⟩,
  ⟨3834353,4096523⟩,
  ⟨3834216,4096394⟩,
  ⟨3834079,4096265⟩,
  ⟨3833942,4096136⟩,
  ⟨3833806,4096007⟩,
  ⟨3833669,4095878⟩,
  ⟨3833532,4095749⟩,
  ⟨3833396,4095621⟩,
  ⟨3833259,4095492⟩,
  ⟨3833122,4095363⟩,
  ⟨3832986,4095234⟩,
  ⟨3832849,4095106⟩,
  ⟨3832713,4094977⟩,
  ⟨3832576,4094849⟩,
  ⟨3832440,4094720⟩,
  ⟨3832304,4094591⟩,
  ⟨3832167,4094463⟩,
  ⟨3832031,4094334⟩,
  ⟨3831895,4094206⟩,
  ⟨3831758,4094078⟩,
  ⟨3831622,4093949⟩,
  ⟨3831486,4093821⟩,
  ⟨3831350,4093693⟩,
  ⟨3831214,4093564⟩,
  ⟨3831077,4093436⟩
]

theorem screenA111900Block03584_03616 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03584 screenA111900Boundary03616 screenA111900Rows03584_03616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 3584 screenA111900Rows03584_03616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows03616_03648 : List CellEndpoint := [
  ⟨3830941,4093308⟩,
  ⟨3830805,4093180⟩,
  ⟨3830669,4093052⟩,
  ⟨3830533,4092923⟩,
  ⟨3830397,4092795⟩,
  ⟨3830262,4092667⟩,
  ⟨3830126,4092539⟩,
  ⟨3829990,4092411⟩,
  ⟨3829854,4092283⟩,
  ⟨3829718,4092155⟩,
  ⟨3829583,4092028⟩,
  ⟨3829447,4091900⟩,
  ⟨3829311,4091772⟩,
  ⟨3829176,4091644⟩,
  ⟨3829040,4091516⟩,
  ⟨3828904,4091389⟩,
  ⟨3828769,4091261⟩,
  ⟨3828633,4091133⟩,
  ⟨3828498,4091006⟩,
  ⟨3828363,4090878⟩,
  ⟨3828227,4090750⟩,
  ⟨3828092,4090623⟩,
  ⟨3827956,4090495⟩,
  ⟨3827821,4090368⟩,
  ⟨3827686,4090240⟩,
  ⟨3827551,4090113⟩,
  ⟨3827415,4089986⟩,
  ⟨3827280,4089858⟩,
  ⟨3827145,4089731⟩,
  ⟨3827010,4089604⟩,
  ⟨3826875,4089476⟩,
  ⟨3826740,4089349⟩
]

theorem screenA111900Block03616_03648 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03616 screenA111900Boundary03648 screenA111900Rows03616_03648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 3616 screenA111900Rows03616_03648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows03648_03680 : List CellEndpoint := [
  ⟨3826605,4089222⟩,
  ⟨3826470,4089095⟩,
  ⟨3826335,4088968⟩,
  ⟨3826200,4088841⟩,
  ⟨3826065,4088714⟩,
  ⟨3825930,4088586⟩,
  ⟨3825795,4088459⟩,
  ⟨3825661,4088332⟩,
  ⟨3825526,4088206⟩,
  ⟨3825391,4088079⟩,
  ⟨3825257,4087952⟩,
  ⟨3825122,4087825⟩,
  ⟨3824987,4087698⟩,
  ⟨3824853,4087571⟩,
  ⟨3824718,4087445⟩,
  ⟨3824584,4087318⟩,
  ⟨3824449,4087191⟩,
  ⟨3824315,4087064⟩,
  ⟨3824180,4086938⟩,
  ⟨3824046,4086811⟩,
  ⟨3823912,4086685⟩,
  ⟨3823777,4086558⟩,
  ⟨3823643,4086432⟩,
  ⟨3823509,4086305⟩,
  ⟨3823374,4086179⟩,
  ⟨3823240,4086052⟩,
  ⟨3823106,4085926⟩,
  ⟨3822972,4085799⟩,
  ⟨3822838,4085673⟩,
  ⟨3822704,4085547⟩,
  ⟨3822570,4085421⟩,
  ⟨3822436,4085294⟩
]

theorem screenA111900Block03648_03680 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03648 screenA111900Boundary03680 screenA111900Rows03648_03680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 3648 screenA111900Rows03648_03680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows03680_03712 : List CellEndpoint := [
  ⟨3822302,4085168⟩,
  ⟨3822168,4085042⟩,
  ⟨3822034,4084916⟩,
  ⟨3821900,4084790⟩,
  ⟨3821766,4084664⟩,
  ⟨3821632,4084538⟩,
  ⟨3821499,4084412⟩,
  ⟨3821365,4084286⟩,
  ⟨3821231,4084160⟩,
  ⟨3821098,4084034⟩,
  ⟨3820964,4083908⟩,
  ⟨3820830,4083782⟩,
  ⟨3820697,4083656⟩,
  ⟨3820563,4083530⟩,
  ⟨3820430,4083404⟩,
  ⟨3820296,4083279⟩,
  ⟨3820163,4083153⟩,
  ⟨3820029,4083027⟩,
  ⟨3819896,4082902⟩,
  ⟨3819762,4082776⟩,
  ⟨3819629,4082650⟩,
  ⟨3819496,4082525⟩,
  ⟨3819363,4082399⟩,
  ⟨3819229,4082274⟩,
  ⟨3819096,4082148⟩,
  ⟨3818963,4082023⟩,
  ⟨3818830,4081898⟩,
  ⟨3818697,4081772⟩,
  ⟨3818564,4081647⟩,
  ⟨3818431,4081522⟩,
  ⟨3818298,4081396⟩,
  ⟨3818165,4081271⟩
]

theorem screenA111900Block03680_03712 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03680 screenA111900Boundary03712 screenA111900Rows03680_03712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 3680 screenA111900Rows03680_03712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows03712_03744 : List CellEndpoint := [
  ⟨3818032,4081146⟩,
  ⟨3817899,4081021⟩,
  ⟨3817766,4080895⟩,
  ⟨3817633,4080770⟩,
  ⟨3817500,4080645⟩,
  ⟨3817367,4080520⟩,
  ⟨3817235,4080395⟩,
  ⟨3817102,4080270⟩,
  ⟨3816969,4080145⟩,
  ⟨3816837,4080020⟩,
  ⟨3816704,4079895⟩,
  ⟨3816571,4079770⟩,
  ⟨3816439,4079645⟩,
  ⟨3816306,4079521⟩,
  ⟨3816174,4079396⟩,
  ⟨3816041,4079271⟩,
  ⟨3815909,4079146⟩,
  ⟨3815776,4079021⟩,
  ⟨3815644,4078897⟩,
  ⟨3815512,4078772⟩,
  ⟨3815379,4078648⟩,
  ⟨3815247,4078523⟩,
  ⟨3815115,4078398⟩,
  ⟨3814983,4078274⟩,
  ⟨3814850,4078149⟩,
  ⟨3814718,4078025⟩,
  ⟨3814586,4077900⟩,
  ⟨3814454,4077776⟩,
  ⟨3814322,4077652⟩,
  ⟨3814190,4077527⟩,
  ⟨3814058,4077403⟩,
  ⟨3813926,4077279⟩
]

theorem screenA111900Block03712_03744 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03712 screenA111900Boundary03744 screenA111900Rows03712_03744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 3712 screenA111900Rows03712_03744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows03744_03776 : List CellEndpoint := [
  ⟨3813794,4077154⟩,
  ⟨3813662,4077030⟩,
  ⟨3813530,4076906⟩,
  ⟨3813398,4076782⟩,
  ⟨3813266,4076658⟩,
  ⟨3813135,4076533⟩,
  ⟨3813003,4076409⟩,
  ⟨3812871,4076285⟩,
  ⟨3812740,4076161⟩,
  ⟨3812608,4076037⟩,
  ⟨3812476,4075913⟩,
  ⟨3812345,4075789⟩,
  ⟨3812213,4075665⟩,
  ⟨3812081,4075542⟩,
  ⟨3811950,4075418⟩,
  ⟨3811818,4075294⟩,
  ⟨3811687,4075170⟩,
  ⟨3811556,4075046⟩,
  ⟨3811424,4074923⟩,
  ⟨3811293,4074799⟩,
  ⟨3811162,4074675⟩,
  ⟨3811030,4074552⟩,
  ⟨3810899,4074428⟩,
  ⟨3810768,4074304⟩,
  ⟨3810637,4074181⟩,
  ⟨3810505,4074057⟩,
  ⟨3810374,4073934⟩,
  ⟨3810243,4073810⟩,
  ⟨3810112,4073687⟩,
  ⟨3809981,4073563⟩,
  ⟨3809850,4073440⟩,
  ⟨3809719,4073317⟩
]

theorem screenA111900Block03744_03776 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03744 screenA111900Boundary03776 screenA111900Rows03744_03776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 3744 screenA111900Rows03744_03776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows03776_03808 : List CellEndpoint := [
  ⟨3809588,4073193⟩,
  ⟨3809457,4073070⟩,
  ⟨3809326,4072947⟩,
  ⟨3809195,4072824⟩,
  ⟨3809065,4072700⟩,
  ⟨3808934,4072577⟩,
  ⟨3808803,4072454⟩,
  ⟨3808672,4072331⟩,
  ⟨3808542,4072208⟩,
  ⟨3808411,4072085⟩,
  ⟨3808280,4071962⟩,
  ⟨3808150,4071839⟩,
  ⟨3808019,4071716⟩,
  ⟨3807888,4071593⟩,
  ⟨3807758,4071470⟩,
  ⟨3807627,4071347⟩,
  ⟨3807497,4071224⟩,
  ⟨3807366,4071101⟩,
  ⟨3807236,4070979⟩,
  ⟨3807106,4070856⟩,
  ⟨3806975,4070733⟩,
  ⟨3806845,4070610⟩,
  ⟨3806715,4070488⟩,
  ⟨3806584,4070365⟩,
  ⟨3806454,4070242⟩,
  ⟨3806324,4070120⟩,
  ⟨3806194,4069997⟩,
  ⟨3806064,4069875⟩,
  ⟨3805934,4069752⟩,
  ⟨3805804,4069630⟩,
  ⟨3805674,4069507⟩,
  ⟨3805544,4069385⟩
]

theorem screenA111900Block03776_03808 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03776 screenA111900Boundary03808 screenA111900Rows03776_03808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 3776 screenA111900Rows03776_03808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows03808_03840 : List CellEndpoint := [
  ⟨3805414,4069262⟩,
  ⟨3805284,4069140⟩,
  ⟨3805154,4069018⟩,
  ⟨3805024,4068895⟩,
  ⟨3804894,4068773⟩,
  ⟨3804764,4068651⟩,
  ⟨3804634,4068529⟩,
  ⟨3804504,4068407⟩,
  ⟨3804375,4068284⟩,
  ⟨3804245,4068162⟩,
  ⟨3804115,4068040⟩,
  ⟨3803986,4067918⟩,
  ⟨3803856,4067796⟩,
  ⟨3803726,4067674⟩,
  ⟨3803597,4067552⟩,
  ⟨3803467,4067430⟩,
  ⟨3803338,4067308⟩,
  ⟨3803208,4067186⟩,
  ⟨3803079,4067064⟩,
  ⟨3802950,4066942⟩,
  ⟨3802820,4066821⟩,
  ⟨3802691,4066699⟩,
  ⟨3802561,4066577⟩,
  ⟨3802432,4066455⟩,
  ⟨3802303,4066334⟩,
  ⟨3802174,4066212⟩,
  ⟨3802044,4066090⟩,
  ⟨3801915,4065969⟩,
  ⟨3801786,4065847⟩,
  ⟨3801657,4065726⟩,
  ⟨3801528,4065604⟩,
  ⟨3801399,4065482⟩
]

theorem screenA111900Block03808_03840 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03808 screenA111900Boundary03840 screenA111900Rows03808_03840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 3808 screenA111900Rows03808_03840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows03840_03872 : List CellEndpoint := [
  ⟨3801270,4065361⟩,
  ⟨3801141,4065240⟩,
  ⟨3801012,4065118⟩,
  ⟨3800883,4064997⟩,
  ⟨3800754,4064875⟩,
  ⟨3800625,4064754⟩,
  ⟨3800496,4064633⟩,
  ⟨3800368,4064511⟩,
  ⟨3800239,4064390⟩,
  ⟨3800110,4064269⟩,
  ⟨3799981,4064148⟩,
  ⟨3799853,4064027⟩,
  ⟨3799724,4063905⟩,
  ⟨3799595,4063784⟩,
  ⟨3799467,4063663⟩,
  ⟨3799338,4063542⟩,
  ⟨3799209,4063421⟩,
  ⟨3799081,4063300⟩,
  ⟨3798952,4063179⟩,
  ⟨3798824,4063058⟩,
  ⟨3798696,4062937⟩,
  ⟨3798567,4062816⟩,
  ⟨3798439,4062696⟩,
  ⟨3798310,4062575⟩,
  ⟨3798182,4062454⟩,
  ⟨3798054,4062333⟩,
  ⟨3797925,4062212⟩,
  ⟨3797797,4062092⟩,
  ⟨3797669,4061971⟩,
  ⟨3797541,4061850⟩,
  ⟨3797413,4061730⟩,
  ⟨3797285,4061609⟩
]

theorem screenA111900Block03840_03872 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03840 screenA111900Boundary03872 screenA111900Rows03840_03872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 3840 screenA111900Rows03840_03872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows03872_03904 : List CellEndpoint := [
  ⟨3797157,4061489⟩,
  ⟨3797028,4061368⟩,
  ⟨3796900,4061248⟩,
  ⟨3796772,4061127⟩,
  ⟨3796644,4061007⟩,
  ⟨3796517,4060886⟩,
  ⟨3796389,4060766⟩,
  ⟨3796261,4060645⟩,
  ⟨3796133,4060525⟩,
  ⟨3796005,4060405⟩,
  ⟨3795877,4060284⟩,
  ⟨3795750,4060164⟩,
  ⟨3795622,4060044⟩,
  ⟨3795494,4059924⟩,
  ⟨3795366,4059803⟩,
  ⟨3795239,4059683⟩,
  ⟨3795111,4059563⟩,
  ⟨3794984,4059443⟩,
  ⟨3794856,4059323⟩,
  ⟨3794728,4059203⟩,
  ⟨3794601,4059083⟩,
  ⟨3794473,4058963⟩,
  ⟨3794346,4058843⟩,
  ⟨3794219,4058723⟩,
  ⟨3794091,4058603⟩,
  ⟨3793964,4058483⟩,
  ⟨3793836,4058363⟩,
  ⟨3793709,4058243⟩,
  ⟨3793582,4058124⟩,
  ⟨3793455,4058004⟩,
  ⟨3793327,4057884⟩,
  ⟨3793200,4057764⟩
]

theorem screenA111900Block03872_03904 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03872 screenA111900Boundary03904 screenA111900Rows03872_03904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 3872 screenA111900Rows03872_03904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows03904_03936 : List CellEndpoint := [
  ⟨3793073,4057645⟩,
  ⟨3792946,4057525⟩,
  ⟨3792819,4057405⟩,
  ⟨3792692,4057286⟩,
  ⟨3792565,4057166⟩,
  ⟨3792438,4057047⟩,
  ⟨3792311,4056927⟩,
  ⟨3792184,4056808⟩,
  ⟨3792057,4056688⟩,
  ⟨3791930,4056569⟩,
  ⟨3791803,4056449⟩,
  ⟨3791676,4056330⟩,
  ⟨3791549,4056211⟩,
  ⟨3791423,4056091⟩,
  ⟨3791296,4055972⟩,
  ⟨3791169,4055853⟩,
  ⟨3791042,4055733⟩,
  ⟨3790916,4055614⟩,
  ⟨3790789,4055495⟩,
  ⟨3790662,4055376⟩,
  ⟨3790536,4055257⟩,
  ⟨3790409,4055138⟩,
  ⟨3790283,4055018⟩,
  ⟨3790156,4054899⟩,
  ⟨3790030,4054780⟩,
  ⟨3789903,4054661⟩,
  ⟨3789777,4054542⟩,
  ⟨3789651,4054423⟩,
  ⟨3789524,4054304⟩,
  ⟨3789398,4054186⟩,
  ⟨3789272,4054067⟩,
  ⟨3789145,4053948⟩
]

theorem screenA111900Block03904_03936 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03904 screenA111900Boundary03936 screenA111900Rows03904_03936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 3904 screenA111900Rows03904_03936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows03936_03968 : List CellEndpoint := [
  ⟨3789019,4053829⟩,
  ⟨3788893,4053710⟩,
  ⟨3788767,4053591⟩,
  ⟨3788640,4053473⟩,
  ⟨3788514,4053354⟩,
  ⟨3788388,4053235⟩,
  ⟨3788262,4053117⟩,
  ⟨3788136,4052998⟩,
  ⟨3788010,4052879⟩,
  ⟨3787884,4052761⟩,
  ⟨3787758,4052642⟩,
  ⟨3787632,4052524⟩,
  ⟨3787506,4052405⟩,
  ⟨3787380,4052287⟩,
  ⟨3787255,4052168⟩,
  ⟨3787129,4052050⟩,
  ⟨3787003,4051932⟩,
  ⟨3786877,4051813⟩,
  ⟨3786751,4051695⟩,
  ⟨3786626,4051577⟩,
  ⟨3786500,4051458⟩,
  ⟨3786374,4051340⟩,
  ⟨3786249,4051222⟩,
  ⟨3786123,4051104⟩,
  ⟨3785998,4050985⟩,
  ⟨3785872,4050867⟩,
  ⟨3785746,4050749⟩,
  ⟨3785621,4050631⟩,
  ⟨3785496,4050513⟩,
  ⟨3785370,4050395⟩,
  ⟨3785245,4050277⟩,
  ⟨3785119,4050159⟩
]

theorem screenA111900Block03936_03968 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03936 screenA111900Boundary03968 screenA111900Rows03936_03968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 3936 screenA111900Rows03936_03968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows03968_04000 : List CellEndpoint := [
  ⟨3784994,4050041⟩,
  ⟨3784869,4049923⟩,
  ⟨3784743,4049805⟩,
  ⟨3784618,4049687⟩,
  ⟨3784493,4049569⟩,
  ⟨3784368,4049452⟩,
  ⟨3784242,4049334⟩,
  ⟨3784117,4049216⟩,
  ⟨3783992,4049098⟩,
  ⟨3783867,4048981⟩,
  ⟨3783742,4048863⟩,
  ⟨3783617,4048745⟩,
  ⟨3783492,4048627⟩,
  ⟨3783367,4048510⟩,
  ⟨3783242,4048392⟩,
  ⟨3783117,4048275⟩,
  ⟨3782992,4048157⟩,
  ⟨3782867,4048040⟩,
  ⟨3782742,4047922⟩,
  ⟨3782618,4047805⟩,
  ⟨3782493,4047687⟩,
  ⟨3782368,4047570⟩,
  ⟨3782243,4047453⟩,
  ⟨3782119,4047335⟩,
  ⟨3781994,4047218⟩,
  ⟨3781869,4047101⟩,
  ⟨3781745,4046983⟩,
  ⟨3781620,4046866⟩,
  ⟨3781495,4046749⟩,
  ⟨3781371,4046632⟩,
  ⟨3781246,4046514⟩,
  ⟨3781122,4046397⟩
]

theorem screenA111900Block03968_04000 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03968 screenA111900Boundary04000 screenA111900Rows03968_04000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 3968 screenA111900Rows03968_04000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows04000_04032 : List CellEndpoint := [
  ⟨3780997,4046280⟩,
  ⟨3780873,4046163⟩,
  ⟨3780749,4046046⟩,
  ⟨3780624,4045929⟩,
  ⟨3780500,4045812⟩,
  ⟨3780375,4045695⟩,
  ⟨3780251,4045578⟩,
  ⟨3780127,4045461⟩,
  ⟨3780003,4045344⟩,
  ⟨3779878,4045227⟩,
  ⟨3779754,4045110⟩,
  ⟨3779630,4044994⟩,
  ⟨3779506,4044877⟩,
  ⟨3779382,4044760⟩,
  ⟨3779258,4044643⟩,
  ⟨3779134,4044527⟩,
  ⟨3779010,4044410⟩,
  ⟨3778886,4044293⟩,
  ⟨3778762,4044177⟩,
  ⟨3778638,4044060⟩,
  ⟨3778514,4043943⟩,
  ⟨3778390,4043827⟩,
  ⟨3778266,4043710⟩,
  ⟨3778142,4043594⟩,
  ⟨3778018,4043477⟩,
  ⟨3777895,4043361⟩,
  ⟨3777771,4043244⟩,
  ⟨3777647,4043128⟩,
  ⟨3777523,4043012⟩,
  ⟨3777400,4042895⟩,
  ⟨3777276,4042779⟩,
  ⟨3777152,4042663⟩
]

theorem screenA111900Block04000_04032 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04000 screenA111900Boundary04032 screenA111900Rows04000_04032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 4000 screenA111900Rows04000_04032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows04032_04064 : List CellEndpoint := [
  ⟨3777029,4042546⟩,
  ⟨3776905,4042430⟩,
  ⟨3776782,4042314⟩,
  ⟨3776658,4042198⟩,
  ⟨3776535,4042081⟩,
  ⟨3776411,4041965⟩,
  ⟨3776288,4041849⟩,
  ⟨3776164,4041733⟩,
  ⟨3776041,4041617⟩,
  ⟨3775918,4041501⟩,
  ⟨3775794,4041385⟩,
  ⟨3775671,4041269⟩,
  ⟨3775548,4041153⟩,
  ⟨3775425,4041037⟩,
  ⟨3775301,4040921⟩,
  ⟨3775178,4040805⟩,
  ⟨3775055,4040689⟩,
  ⟨3774932,4040573⟩,
  ⟨3774809,4040458⟩,
  ⟨3774686,4040342⟩,
  ⟨3774563,4040226⟩,
  ⟨3774440,4040110⟩,
  ⟨3774317,4039995⟩,
  ⟨3774194,4039879⟩,
  ⟨3774071,4039763⟩,
  ⟨3773948,4039647⟩,
  ⟨3773825,4039532⟩,
  ⟨3773702,4039416⟩,
  ⟨3773579,4039301⟩,
  ⟨3773456,4039185⟩,
  ⟨3773333,4039070⟩,
  ⟨3773211,4038954⟩
]

theorem screenA111900Block04032_04064 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04032 screenA111900Boundary04064 screenA111900Rows04032_04064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 4032 screenA111900Rows04032_04064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows04064_04096 : List CellEndpoint := [
  ⟨3773088,4038839⟩,
  ⟨3772965,4038723⟩,
  ⟨3772843,4038608⟩,
  ⟨3772720,4038492⟩,
  ⟨3772597,4038377⟩,
  ⟨3772475,4038262⟩,
  ⟨3772352,4038146⟩,
  ⟨3772230,4038031⟩,
  ⟨3772107,4037916⟩,
  ⟨3771984,4037801⟩,
  ⟨3771862,4037685⟩,
  ⟨3771740,4037570⟩,
  ⟨3771617,4037455⟩,
  ⟨3771495,4037340⟩,
  ⟨3771372,4037225⟩,
  ⟨3771250,4037110⟩,
  ⟨3771128,4036995⟩,
  ⟨3771005,4036880⟩,
  ⟨3770883,4036765⟩,
  ⟨3770761,4036650⟩,
  ⟨3770639,4036535⟩,
  ⟨3770517,4036420⟩,
  ⟨3770394,4036305⟩,
  ⟨3770272,4036190⟩,
  ⟨3770150,4036075⟩,
  ⟨3770028,4035960⟩,
  ⟨3769906,4035846⟩,
  ⟨3769784,4035731⟩,
  ⟨3769662,4035616⟩,
  ⟨3769540,4035501⟩,
  ⟨3769418,4035387⟩,
  ⟨3769296,4035272⟩
]

theorem screenA111900Block04064_04096 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04064 screenA111900Boundary04096 screenA111900Rows04064_04096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 4064 screenA111900Rows04064_04096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows03584_03648 : List CellEndpoint := screenA111900Rows03584_03616++screenA111900Rows03616_03648
theorem screenA111900Block03584_03648 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03584 screenA111900Boundary03648 screenA111900Rows03584_03648 :=
  screenA111900Block03584_03616.append screenA111900Block03616_03648

def screenA111900Rows03648_03712 : List CellEndpoint := screenA111900Rows03648_03680++screenA111900Rows03680_03712
theorem screenA111900Block03648_03712 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03648 screenA111900Boundary03712 screenA111900Rows03648_03712 :=
  screenA111900Block03648_03680.append screenA111900Block03680_03712

def screenA111900Rows03584_03712 : List CellEndpoint := screenA111900Rows03584_03648++screenA111900Rows03648_03712
theorem screenA111900Block03584_03712 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03584 screenA111900Boundary03712 screenA111900Rows03584_03712 :=
  screenA111900Block03584_03648.append screenA111900Block03648_03712

def screenA111900Rows03712_03776 : List CellEndpoint := screenA111900Rows03712_03744++screenA111900Rows03744_03776
theorem screenA111900Block03712_03776 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03712 screenA111900Boundary03776 screenA111900Rows03712_03776 :=
  screenA111900Block03712_03744.append screenA111900Block03744_03776

def screenA111900Rows03776_03840 : List CellEndpoint := screenA111900Rows03776_03808++screenA111900Rows03808_03840
theorem screenA111900Block03776_03840 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03776 screenA111900Boundary03840 screenA111900Rows03776_03840 :=
  screenA111900Block03776_03808.append screenA111900Block03808_03840

def screenA111900Rows03712_03840 : List CellEndpoint := screenA111900Rows03712_03776++screenA111900Rows03776_03840
theorem screenA111900Block03712_03840 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03712 screenA111900Boundary03840 screenA111900Rows03712_03840 :=
  screenA111900Block03712_03776.append screenA111900Block03776_03840

def screenA111900Rows03584_03840 : List CellEndpoint := screenA111900Rows03584_03712++screenA111900Rows03712_03840
theorem screenA111900Block03584_03840 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03584 screenA111900Boundary03840 screenA111900Rows03584_03840 :=
  screenA111900Block03584_03712.append screenA111900Block03712_03840

def screenA111900Rows03840_03904 : List CellEndpoint := screenA111900Rows03840_03872++screenA111900Rows03872_03904
theorem screenA111900Block03840_03904 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03840 screenA111900Boundary03904 screenA111900Rows03840_03904 :=
  screenA111900Block03840_03872.append screenA111900Block03872_03904

def screenA111900Rows03904_03968 : List CellEndpoint := screenA111900Rows03904_03936++screenA111900Rows03936_03968
theorem screenA111900Block03904_03968 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03904 screenA111900Boundary03968 screenA111900Rows03904_03968 :=
  screenA111900Block03904_03936.append screenA111900Block03936_03968

def screenA111900Rows03840_03968 : List CellEndpoint := screenA111900Rows03840_03904++screenA111900Rows03904_03968
theorem screenA111900Block03840_03968 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03840 screenA111900Boundary03968 screenA111900Rows03840_03968 :=
  screenA111900Block03840_03904.append screenA111900Block03904_03968

def screenA111900Rows03968_04032 : List CellEndpoint := screenA111900Rows03968_04000++screenA111900Rows04000_04032
theorem screenA111900Block03968_04032 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03968 screenA111900Boundary04032 screenA111900Rows03968_04032 :=
  screenA111900Block03968_04000.append screenA111900Block04000_04032

def screenA111900Rows04032_04096 : List CellEndpoint := screenA111900Rows04032_04064++screenA111900Rows04064_04096
theorem screenA111900Block04032_04096 : GridCertificateBlock screenA111900Parameters screenA111900Boundary04032 screenA111900Boundary04096 screenA111900Rows04032_04096 :=
  screenA111900Block04032_04064.append screenA111900Block04064_04096

def screenA111900Rows03968_04096 : List CellEndpoint := screenA111900Rows03968_04032++screenA111900Rows04032_04096
theorem screenA111900Block03968_04096 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03968 screenA111900Boundary04096 screenA111900Rows03968_04096 :=
  screenA111900Block03968_04032.append screenA111900Block04032_04096

def screenA111900Rows03840_04096 : List CellEndpoint := screenA111900Rows03840_03968++screenA111900Rows03968_04096
theorem screenA111900Block03840_04096 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03840 screenA111900Boundary04096 screenA111900Rows03840_04096 :=
  screenA111900Block03840_03968.append screenA111900Block03968_04096

def screenA111900Rows03584_04096 : List CellEndpoint := screenA111900Rows03584_03840++screenA111900Rows03840_04096
theorem screenA111900Block03584_04096 : GridCertificateBlock screenA111900Parameters screenA111900Boundary03584 screenA111900Boundary04096 screenA111900Rows03584_04096 :=
  screenA111900Block03584_03840.append screenA111900Block03840_04096

end V8.RealModel.ScreenGrid
