import V8Math.ScreenA142000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA142000Rows04096_04128 : List CellEndpoint := [
  ⟨3832108,4094398⟩,
  ⟨3831988,4094285⟩,
  ⟨3831868,4094172⟩,
  ⟨3831748,4094059⟩,
  ⟨3831628,4093946⟩,
  ⟨3831508,4093832⟩,
  ⟨3831388,4093719⟩,
  ⟨3831268,4093606⟩,
  ⟨3831149,4093494⟩,
  ⟨3831029,4093381⟩,
  ⟨3830909,4093268⟩,
  ⟨3830789,4093155⟩,
  ⟨3830669,4093042⟩,
  ⟨3830549,4092929⟩,
  ⟨3830430,4092816⟩,
  ⟨3830310,4092704⟩,
  ⟨3830190,4092591⟩,
  ⟨3830071,4092478⟩,
  ⟨3829951,4092365⟩,
  ⟨3829831,4092253⟩,
  ⟨3829712,4092140⟩,
  ⟨3829592,4092027⟩,
  ⟨3829473,4091915⟩,
  ⟨3829353,4091802⟩,
  ⟨3829234,4091690⟩,
  ⟨3829114,4091577⟩,
  ⟨3828995,4091465⟩,
  ⟨3828875,4091352⟩,
  ⟨3828756,4091240⟩,
  ⟨3828637,4091127⟩,
  ⟨3828517,4091015⟩,
  ⟨3828398,4090902⟩
]

theorem screenA142000Block04096_04128 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04096 screenA142000Boundary04128 screenA142000Rows04096_04128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 4096 screenA142000Rows04096_04128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows04128_04160 : List CellEndpoint := [
  ⟨3828279,4090790⟩,
  ⟨3828160,4090678⟩,
  ⟨3828040,4090565⟩,
  ⟨3827921,4090453⟩,
  ⟨3827802,4090341⟩,
  ⟨3827683,4090229⟩,
  ⟨3827564,4090116⟩,
  ⟨3827445,4090004⟩,
  ⟨3827326,4089892⟩,
  ⟨3827207,4089780⟩,
  ⟨3827088,4089668⟩,
  ⟨3826969,4089556⟩,
  ⟨3826850,4089443⟩,
  ⟨3826731,4089331⟩,
  ⟨3826612,4089219⟩,
  ⟨3826493,4089107⟩,
  ⟨3826374,4088995⟩,
  ⟨3826255,4088883⟩,
  ⟨3826136,4088772⟩,
  ⟨3826017,4088660⟩,
  ⟨3825899,4088548⟩,
  ⟨3825780,4088436⟩,
  ⟨3825661,4088324⟩,
  ⟨3825543,4088212⟩,
  ⟨3825424,4088100⟩,
  ⟨3825305,4087989⟩,
  ⟨3825187,4087877⟩,
  ⟨3825068,4087765⟩,
  ⟨3824949,4087654⟩,
  ⟨3824831,4087542⟩,
  ⟨3824712,4087430⟩,
  ⟨3824594,4087319⟩
]

theorem screenA142000Block04128_04160 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04128 screenA142000Boundary04160 screenA142000Rows04128_04160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 4128 screenA142000Rows04128_04160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows04160_04192 : List CellEndpoint := [
  ⟨3824475,4087207⟩,
  ⟨3824357,4087096⟩,
  ⟨3824239,4086984⟩,
  ⟨3824120,4086872⟩,
  ⟨3824002,4086761⟩,
  ⟨3823884,4086650⟩,
  ⟨3823765,4086538⟩,
  ⟨3823647,4086427⟩,
  ⟨3823529,4086315⟩,
  ⟨3823410,4086204⟩,
  ⟨3823292,4086093⟩,
  ⟨3823174,4085981⟩,
  ⟨3823056,4085870⟩,
  ⟨3822938,4085759⟩,
  ⟨3822820,4085647⟩,
  ⟨3822702,4085536⟩,
  ⟨3822583,4085425⟩,
  ⟨3822465,4085314⟩,
  ⟨3822347,4085203⟩,
  ⟨3822229,4085091⟩,
  ⟨3822111,4084980⟩,
  ⟨3821993,4084869⟩,
  ⟨3821876,4084758⟩,
  ⟨3821758,4084647⟩,
  ⟨3821640,4084536⟩,
  ⟨3821522,4084425⟩,
  ⟨3821404,4084314⟩,
  ⟨3821286,4084203⟩,
  ⟨3821169,4084092⟩,
  ⟨3821051,4083981⟩,
  ⟨3820933,4083871⟩,
  ⟨3820815,4083760⟩
]

theorem screenA142000Block04160_04192 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04160 screenA142000Boundary04192 screenA142000Rows04160_04192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 4160 screenA142000Rows04160_04192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows04192_04224 : List CellEndpoint := [
  ⟨3820698,4083649⟩,
  ⟨3820580,4083538⟩,
  ⟨3820463,4083427⟩,
  ⟨3820345,4083317⟩,
  ⟨3820227,4083206⟩,
  ⟨3820110,4083095⟩,
  ⟨3819992,4082984⟩,
  ⟨3819875,4082874⟩,
  ⟨3819757,4082763⟩,
  ⟨3819640,4082652⟩,
  ⟨3819523,4082542⟩,
  ⟨3819405,4082431⟩,
  ⟨3819288,4082321⟩,
  ⟨3819170,4082210⟩,
  ⟨3819053,4082100⟩,
  ⟨3818936,4081989⟩,
  ⟨3818819,4081879⟩,
  ⟨3818701,4081768⟩,
  ⟨3818584,4081658⟩,
  ⟨3818467,4081548⟩,
  ⟨3818350,4081437⟩,
  ⟨3818233,4081327⟩,
  ⟨3818115,4081217⟩,
  ⟨3817998,4081106⟩,
  ⟨3817881,4080996⟩,
  ⟨3817764,4080886⟩,
  ⟨3817647,4080776⟩,
  ⟨3817530,4080665⟩,
  ⟨3817413,4080555⟩,
  ⟨3817296,4080445⟩,
  ⟨3817179,4080335⟩,
  ⟨3817062,4080225⟩
]

theorem screenA142000Block04192_04224 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04192 screenA142000Boundary04224 screenA142000Rows04192_04224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 4192 screenA142000Rows04192_04224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows04224_04256 : List CellEndpoint := [
  ⟨3816946,4080115⟩,
  ⟨3816829,4080005⟩,
  ⟨3816712,4079895⟩,
  ⟨3816595,4079785⟩,
  ⟨3816478,4079675⟩,
  ⟨3816362,4079565⟩,
  ⟨3816245,4079455⟩,
  ⟨3816128,4079345⟩,
  ⟨3816011,4079235⟩,
  ⟨3815895,4079125⟩,
  ⟨3815778,4079015⟩,
  ⟨3815661,4078906⟩,
  ⟨3815545,4078796⟩,
  ⟨3815428,4078686⟩,
  ⟨3815312,4078576⟩,
  ⟨3815195,4078467⟩,
  ⟨3815079,4078357⟩,
  ⟨3814962,4078247⟩,
  ⟨3814846,4078138⟩,
  ⟨3814729,4078028⟩,
  ⟨3814613,4077918⟩,
  ⟨3814497,4077809⟩,
  ⟨3814380,4077699⟩,
  ⟨3814264,4077590⟩,
  ⟨3814148,4077480⟩,
  ⟨3814031,4077371⟩,
  ⟨3813915,4077261⟩,
  ⟨3813799,4077152⟩,
  ⟨3813683,4077042⟩,
  ⟨3813567,4076933⟩,
  ⟨3813450,4076824⟩,
  ⟨3813334,4076714⟩
]

theorem screenA142000Block04224_04256 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04224 screenA142000Boundary04256 screenA142000Rows04224_04256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 4224 screenA142000Rows04224_04256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows04256_04288 : List CellEndpoint := [
  ⟨3813218,4076605⟩,
  ⟨3813102,4076496⟩,
  ⟨3812986,4076386⟩,
  ⟨3812870,4076277⟩,
  ⟨3812754,4076168⟩,
  ⟨3812638,4076059⟩,
  ⟨3812522,4075949⟩,
  ⟨3812406,4075840⟩,
  ⟨3812290,4075731⟩,
  ⟨3812174,4075622⟩,
  ⟨3812059,4075513⟩,
  ⟨3811943,4075404⟩,
  ⟨3811827,4075295⟩,
  ⟨3811711,4075186⟩,
  ⟨3811595,4075077⟩,
  ⟨3811480,4074968⟩,
  ⟨3811364,4074859⟩,
  ⟨3811248,4074750⟩,
  ⟨3811133,4074641⟩,
  ⟨3811017,4074532⟩,
  ⟨3810901,4074423⟩,
  ⟨3810786,4074314⟩,
  ⟨3810670,4074205⟩,
  ⟨3810555,4074097⟩,
  ⟨3810439,4073988⟩,
  ⟨3810323,4073879⟩,
  ⟨3810208,4073770⟩,
  ⟨3810093,4073662⟩,
  ⟨3809977,4073553⟩,
  ⟨3809862,4073444⟩,
  ⟨3809746,4073336⟩,
  ⟨3809631,4073227⟩
]

theorem screenA142000Block04256_04288 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04256 screenA142000Boundary04288 screenA142000Rows04256_04288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 4256 screenA142000Rows04256_04288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows04288_04320 : List CellEndpoint := [
  ⟨3809516,4073118⟩,
  ⟨3809400,4073010⟩,
  ⟨3809285,4072901⟩,
  ⟨3809170,4072793⟩,
  ⟨3809054,4072684⟩,
  ⟨3808939,4072576⟩,
  ⟨3808824,4072467⟩,
  ⟨3808709,4072359⟩,
  ⟨3808594,4072250⟩,
  ⟨3808479,4072142⟩,
  ⟨3808364,4072034⟩,
  ⟨3808248,4071925⟩,
  ⟨3808133,4071817⟩,
  ⟨3808018,4071709⟩,
  ⟨3807903,4071600⟩,
  ⟨3807788,4071492⟩,
  ⟨3807673,4071384⟩,
  ⟨3807558,4071276⟩,
  ⟨3807444,4071168⟩,
  ⟨3807329,4071059⟩,
  ⟨3807214,4070951⟩,
  ⟨3807099,4070843⟩,
  ⟨3806984,4070735⟩,
  ⟨3806869,4070627⟩,
  ⟨3806755,4070519⟩,
  ⟨3806640,4070411⟩,
  ⟨3806525,4070303⟩,
  ⟨3806410,4070195⟩,
  ⟨3806296,4070087⟩,
  ⟨3806181,4069979⟩,
  ⟨3806066,4069871⟩,
  ⟨3805952,4069763⟩
]

theorem screenA142000Block04288_04320 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04288 screenA142000Boundary04320 screenA142000Rows04288_04320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 4288 screenA142000Rows04288_04320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows04320_04352 : List CellEndpoint := [
  ⟨3805837,4069655⟩,
  ⟨3805723,4069547⟩,
  ⟨3805608,4069440⟩,
  ⟨3805494,4069332⟩,
  ⟨3805379,4069224⟩,
  ⟨3805265,4069116⟩,
  ⟨3805150,4069008⟩,
  ⟨3805036,4068901⟩,
  ⟨3804921,4068793⟩,
  ⟨3804807,4068685⟩,
  ⟨3804693,4068578⟩,
  ⟨3804578,4068470⟩,
  ⟨3804464,4068362⟩,
  ⟨3804350,4068255⟩,
  ⟨3804236,4068147⟩,
  ⟨3804121,4068040⟩,
  ⟨3804007,4067932⟩,
  ⟨3803893,4067825⟩,
  ⟨3803779,4067717⟩,
  ⟨3803665,4067610⟩,
  ⟨3803550,4067502⟩,
  ⟨3803436,4067395⟩,
  ⟨3803322,4067288⟩,
  ⟨3803208,4067180⟩,
  ⟨3803094,4067073⟩,
  ⟨3802980,4066966⟩,
  ⟨3802866,4066858⟩,
  ⟨3802752,4066751⟩,
  ⟨3802638,4066644⟩,
  ⟨3802524,4066536⟩,
  ⟨3802411,4066429⟩,
  ⟨3802297,4066322⟩
]

theorem screenA142000Block04320_04352 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04320 screenA142000Boundary04352 screenA142000Rows04320_04352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 4320 screenA142000Rows04320_04352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows04352_04384 : List CellEndpoint := [
  ⟨3802183,4066215⟩,
  ⟨3802069,4066108⟩,
  ⟨3801955,4066001⟩,
  ⟨3801841,4065894⟩,
  ⟨3801728,4065786⟩,
  ⟨3801614,4065679⟩,
  ⟨3801500,4065572⟩,
  ⟨3801387,4065465⟩,
  ⟨3801273,4065358⟩,
  ⟨3801159,4065251⟩,
  ⟨3801046,4065144⟩,
  ⟨3800932,4065038⟩,
  ⟨3800819,4064931⟩,
  ⟨3800705,4064824⟩,
  ⟨3800592,4064717⟩,
  ⟨3800478,4064610⟩,
  ⟨3800365,4064503⟩,
  ⟨3800251,4064396⟩,
  ⟨3800138,4064290⟩,
  ⟨3800024,4064183⟩,
  ⟨3799911,4064076⟩,
  ⟨3799798,4063970⟩,
  ⟨3799684,4063863⟩,
  ⟨3799571,4063756⟩,
  ⟨3799458,4063650⟩,
  ⟨3799344,4063543⟩,
  ⟨3799231,4063436⟩,
  ⟨3799118,4063330⟩,
  ⟨3799005,4063223⟩,
  ⟨3798891,4063117⟩,
  ⟨3798778,4063010⟩,
  ⟨3798665,4062904⟩
]

theorem screenA142000Block04352_04384 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04352 screenA142000Boundary04384 screenA142000Rows04352_04384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 4352 screenA142000Rows04352_04384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows04384_04416 : List CellEndpoint := [
  ⟨3798552,4062797⟩,
  ⟨3798439,4062691⟩,
  ⟨3798326,4062584⟩,
  ⟨3798213,4062478⟩,
  ⟨3798100,4062372⟩,
  ⟨3797987,4062265⟩,
  ⟨3797874,4062159⟩,
  ⟨3797761,4062053⟩,
  ⟨3797648,4061946⟩,
  ⟨3797535,4061840⟩,
  ⟨3797422,4061734⟩,
  ⟨3797309,4061628⟩,
  ⟨3797197,4061521⟩,
  ⟨3797084,4061415⟩,
  ⟨3796971,4061309⟩,
  ⟨3796858,4061203⟩,
  ⟨3796745,4061097⟩,
  ⟨3796633,4060991⟩,
  ⟨3796520,4060885⟩,
  ⟨3796407,4060779⟩,
  ⟨3796295,4060673⟩,
  ⟨3796182,4060567⟩,
  ⟨3796069,4060461⟩,
  ⟨3795957,4060355⟩,
  ⟨3795844,4060249⟩,
  ⟨3795732,4060143⟩,
  ⟨3795619,4060037⟩,
  ⟨3795507,4059931⟩,
  ⟨3795394,4059825⟩,
  ⟨3795282,4059719⟩,
  ⟨3795169,4059613⟩,
  ⟨3795057,4059508⟩
]

theorem screenA142000Block04384_04416 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04384 screenA142000Boundary04416 screenA142000Rows04384_04416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 4384 screenA142000Rows04384_04416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows04416_04448 : List CellEndpoint := [
  ⟨3794945,4059402⟩,
  ⟨3794832,4059296⟩,
  ⟨3794720,4059190⟩,
  ⟨3794608,4059085⟩,
  ⟨3794495,4058979⟩,
  ⟨3794383,4058873⟩,
  ⟨3794271,4058768⟩,
  ⟨3794158,4058662⟩,
  ⟨3794046,4058556⟩,
  ⟨3793934,4058451⟩,
  ⟨3793822,4058345⟩,
  ⟨3793710,4058240⟩,
  ⟨3793598,4058134⟩,
  ⟨3793486,4058029⟩,
  ⟨3793374,4057923⟩,
  ⟨3793261,4057818⟩,
  ⟨3793149,4057712⟩,
  ⟨3793037,4057607⟩,
  ⟨3792925,4057502⟩,
  ⟨3792813,4057396⟩,
  ⟨3792702,4057291⟩,
  ⟨3792590,4057186⟩,
  ⟨3792478,4057080⟩,
  ⟨3792366,4056975⟩,
  ⟨3792254,4056870⟩,
  ⟨3792142,4056764⟩,
  ⟨3792030,4056659⟩,
  ⟨3791919,4056554⟩,
  ⟨3791807,4056449⟩,
  ⟨3791695,4056344⟩,
  ⟨3791583,4056239⟩,
  ⟨3791472,4056134⟩
]

theorem screenA142000Block04416_04448 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04416 screenA142000Boundary04448 screenA142000Rows04416_04448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 4416 screenA142000Rows04416_04448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows04448_04480 : List CellEndpoint := [
  ⟨3791360,4056028⟩,
  ⟨3791248,4055923⟩,
  ⟨3791137,4055818⟩,
  ⟨3791025,4055713⟩,
  ⟨3790914,4055608⟩,
  ⟨3790802,4055503⟩,
  ⟨3790690,4055398⟩,
  ⟨3790579,4055293⟩,
  ⟨3790467,4055188⟩,
  ⟨3790356,4055084⟩,
  ⟨3790244,4054979⟩,
  ⟨3790133,4054874⟩,
  ⟨3790022,4054769⟩,
  ⟨3789910,4054664⟩,
  ⟨3789799,4054559⟩,
  ⟨3789688,4054455⟩,
  ⟨3789576,4054350⟩,
  ⟨3789465,4054245⟩,
  ⟨3789354,4054140⟩,
  ⟨3789242,4054036⟩,
  ⟨3789131,4053931⟩,
  ⟨3789020,4053826⟩,
  ⟨3788909,4053722⟩,
  ⟨3788798,4053617⟩,
  ⟨3788686,4053513⟩,
  ⟨3788575,4053408⟩,
  ⟨3788464,4053303⟩,
  ⟨3788353,4053199⟩,
  ⟨3788242,4053094⟩,
  ⟨3788131,4052990⟩,
  ⟨3788020,4052886⟩,
  ⟨3787909,4052781⟩
]

theorem screenA142000Block04448_04480 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04448 screenA142000Boundary04480 screenA142000Rows04448_04480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 4448 screenA142000Rows04448_04480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows04480_04512 : List CellEndpoint := [
  ⟨3787798,4052677⟩,
  ⟨3787687,4052572⟩,
  ⟨3787576,4052468⟩,
  ⟨3787465,4052364⟩,
  ⟨3787354,4052259⟩,
  ⟨3787244,4052155⟩,
  ⟨3787133,4052051⟩,
  ⟨3787022,4051946⟩,
  ⟨3786911,4051842⟩,
  ⟨3786800,4051738⟩,
  ⟨3786690,4051634⟩,
  ⟨3786579,4051529⟩,
  ⟨3786468,4051425⟩,
  ⟨3786357,4051321⟩,
  ⟨3786247,4051217⟩,
  ⟨3786136,4051113⟩,
  ⟨3786025,4051009⟩,
  ⟨3785915,4050905⟩,
  ⟨3785804,4050801⟩,
  ⟨3785694,4050697⟩,
  ⟨3785583,4050593⟩,
  ⟨3785473,4050489⟩,
  ⟨3785362,4050385⟩,
  ⟨3785252,4050281⟩,
  ⟨3785141,4050177⟩,
  ⟨3785031,4050073⟩,
  ⟨3784920,4049969⟩,
  ⟨3784810,4049865⟩,
  ⟨3784700,4049761⟩,
  ⟨3784589,4049658⟩,
  ⟨3784479,4049554⟩,
  ⟨3784369,4049450⟩
]

theorem screenA142000Block04480_04512 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04480 screenA142000Boundary04512 screenA142000Rows04480_04512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 4480 screenA142000Rows04480_04512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows04512_04544 : List CellEndpoint := [
  ⟨3784258,4049346⟩,
  ⟨3784148,4049243⟩,
  ⟨3784038,4049139⟩,
  ⟨3783928,4049035⟩,
  ⟨3783818,4048931⟩,
  ⟨3783707,4048828⟩,
  ⟨3783597,4048724⟩,
  ⟨3783487,4048621⟩,
  ⟨3783377,4048517⟩,
  ⟨3783267,4048413⟩,
  ⟨3783157,4048310⟩,
  ⟨3783047,4048206⟩,
  ⟨3782937,4048103⟩,
  ⟨3782827,4047999⟩,
  ⟨3782717,4047896⟩,
  ⟨3782607,4047792⟩,
  ⟨3782497,4047689⟩,
  ⟨3782387,4047586⟩,
  ⟨3782277,4047482⟩,
  ⟨3782167,4047379⟩,
  ⟨3782057,4047276⟩,
  ⟨3781948,4047172⟩,
  ⟨3781838,4047069⟩,
  ⟨3781728,4046966⟩,
  ⟨3781618,4046862⟩,
  ⟨3781508,4046759⟩,
  ⟨3781399,4046656⟩,
  ⟨3781289,4046553⟩,
  ⟨3781179,4046449⟩,
  ⟨3781070,4046346⟩,
  ⟨3780960,4046243⟩,
  ⟨3780850,4046140⟩
]

theorem screenA142000Block04512_04544 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04512 screenA142000Boundary04544 screenA142000Rows04512_04544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 4512 screenA142000Rows04512_04544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows04544_04576 : List CellEndpoint := [
  ⟨3780741,4046037⟩,
  ⟨3780631,4045934⟩,
  ⟨3780522,4045831⟩,
  ⟨3780412,4045728⟩,
  ⟨3780303,4045625⟩,
  ⟨3780193,4045522⟩,
  ⟨3780084,4045419⟩,
  ⟨3779974,4045316⟩,
  ⟨3779865,4045213⟩,
  ⟨3779755,4045110⟩,
  ⟨3779646,4045007⟩,
  ⟨3779537,4044904⟩,
  ⟨3779427,4044801⟩,
  ⟨3779318,4044699⟩,
  ⟨3779209,4044596⟩,
  ⟨3779099,4044493⟩,
  ⟨3778990,4044390⟩,
  ⟨3778881,4044287⟩,
  ⟨3778772,4044185⟩,
  ⟨3778663,4044082⟩,
  ⟨3778553,4043979⟩,
  ⟨3778444,4043877⟩,
  ⟨3778335,4043774⟩,
  ⟨3778226,4043671⟩,
  ⟨3778117,4043569⟩,
  ⟨3778008,4043466⟩,
  ⟨3777899,4043363⟩,
  ⟨3777790,4043261⟩,
  ⟨3777681,4043158⟩,
  ⟨3777572,4043056⟩,
  ⟨3777463,4042953⟩,
  ⟨3777354,4042851⟩
]

theorem screenA142000Block04544_04576 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04544 screenA142000Boundary04576 screenA142000Rows04544_04576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 4544 screenA142000Rows04544_04576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows04576_04608 : List CellEndpoint := [
  ⟨3777245,4042748⟩,
  ⟨3777136,4042646⟩,
  ⟨3777027,4042544⟩,
  ⟨3776918,4042441⟩,
  ⟨3776810,4042339⟩,
  ⟨3776701,4042236⟩,
  ⟨3776592,4042134⟩,
  ⟨3776483,4042032⟩,
  ⟨3776374,4041930⟩,
  ⟨3776266,4041827⟩,
  ⟨3776157,4041725⟩,
  ⟨3776048,4041623⟩,
  ⟨3775940,4041521⟩,
  ⟨3775831,4041418⟩,
  ⟨3775722,4041316⟩,
  ⟨3775614,4041214⟩,
  ⟨3775505,4041112⟩,
  ⟨3775397,4041010⟩,
  ⟨3775288,4040908⟩,
  ⟨3775180,4040806⟩,
  ⟨3775071,4040704⟩,
  ⟨3774963,4040602⟩,
  ⟨3774854,4040500⟩,
  ⟨3774746,4040398⟩,
  ⟨3774637,4040296⟩,
  ⟨3774529,4040194⟩,
  ⟨3774420,4040092⟩,
  ⟨3774312,4039990⟩,
  ⟨3774204,4039888⟩,
  ⟨3774095,4039786⟩,
  ⟨3773987,4039684⟩,
  ⟨3773879,4039582⟩
]

theorem screenA142000Block04576_04608 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04576 screenA142000Boundary04608 screenA142000Rows04576_04608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 4576 screenA142000Rows04576_04608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows04096_04160 : List CellEndpoint := screenA142000Rows04096_04128++screenA142000Rows04128_04160
theorem screenA142000Block04096_04160 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04096 screenA142000Boundary04160 screenA142000Rows04096_04160 :=
  screenA142000Block04096_04128.append screenA142000Block04128_04160

def screenA142000Rows04160_04224 : List CellEndpoint := screenA142000Rows04160_04192++screenA142000Rows04192_04224
theorem screenA142000Block04160_04224 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04160 screenA142000Boundary04224 screenA142000Rows04160_04224 :=
  screenA142000Block04160_04192.append screenA142000Block04192_04224

def screenA142000Rows04096_04224 : List CellEndpoint := screenA142000Rows04096_04160++screenA142000Rows04160_04224
theorem screenA142000Block04096_04224 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04096 screenA142000Boundary04224 screenA142000Rows04096_04224 :=
  screenA142000Block04096_04160.append screenA142000Block04160_04224

def screenA142000Rows04224_04288 : List CellEndpoint := screenA142000Rows04224_04256++screenA142000Rows04256_04288
theorem screenA142000Block04224_04288 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04224 screenA142000Boundary04288 screenA142000Rows04224_04288 :=
  screenA142000Block04224_04256.append screenA142000Block04256_04288

def screenA142000Rows04288_04352 : List CellEndpoint := screenA142000Rows04288_04320++screenA142000Rows04320_04352
theorem screenA142000Block04288_04352 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04288 screenA142000Boundary04352 screenA142000Rows04288_04352 :=
  screenA142000Block04288_04320.append screenA142000Block04320_04352

def screenA142000Rows04224_04352 : List CellEndpoint := screenA142000Rows04224_04288++screenA142000Rows04288_04352
theorem screenA142000Block04224_04352 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04224 screenA142000Boundary04352 screenA142000Rows04224_04352 :=
  screenA142000Block04224_04288.append screenA142000Block04288_04352

def screenA142000Rows04096_04352 : List CellEndpoint := screenA142000Rows04096_04224++screenA142000Rows04224_04352
theorem screenA142000Block04096_04352 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04096 screenA142000Boundary04352 screenA142000Rows04096_04352 :=
  screenA142000Block04096_04224.append screenA142000Block04224_04352

def screenA142000Rows04352_04416 : List CellEndpoint := screenA142000Rows04352_04384++screenA142000Rows04384_04416
theorem screenA142000Block04352_04416 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04352 screenA142000Boundary04416 screenA142000Rows04352_04416 :=
  screenA142000Block04352_04384.append screenA142000Block04384_04416

def screenA142000Rows04416_04480 : List CellEndpoint := screenA142000Rows04416_04448++screenA142000Rows04448_04480
theorem screenA142000Block04416_04480 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04416 screenA142000Boundary04480 screenA142000Rows04416_04480 :=
  screenA142000Block04416_04448.append screenA142000Block04448_04480

def screenA142000Rows04352_04480 : List CellEndpoint := screenA142000Rows04352_04416++screenA142000Rows04416_04480
theorem screenA142000Block04352_04480 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04352 screenA142000Boundary04480 screenA142000Rows04352_04480 :=
  screenA142000Block04352_04416.append screenA142000Block04416_04480

def screenA142000Rows04480_04544 : List CellEndpoint := screenA142000Rows04480_04512++screenA142000Rows04512_04544
theorem screenA142000Block04480_04544 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04480 screenA142000Boundary04544 screenA142000Rows04480_04544 :=
  screenA142000Block04480_04512.append screenA142000Block04512_04544

def screenA142000Rows04544_04608 : List CellEndpoint := screenA142000Rows04544_04576++screenA142000Rows04576_04608
theorem screenA142000Block04544_04608 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04544 screenA142000Boundary04608 screenA142000Rows04544_04608 :=
  screenA142000Block04544_04576.append screenA142000Block04576_04608

def screenA142000Rows04480_04608 : List CellEndpoint := screenA142000Rows04480_04544++screenA142000Rows04544_04608
theorem screenA142000Block04480_04608 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04480 screenA142000Boundary04608 screenA142000Rows04480_04608 :=
  screenA142000Block04480_04544.append screenA142000Block04544_04608

def screenA142000Rows04352_04608 : List CellEndpoint := screenA142000Rows04352_04480++screenA142000Rows04480_04608
theorem screenA142000Block04352_04608 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04352 screenA142000Boundary04608 screenA142000Rows04352_04608 :=
  screenA142000Block04352_04480.append screenA142000Block04480_04608

def screenA142000Rows04096_04608 : List CellEndpoint := screenA142000Rows04096_04352++screenA142000Rows04352_04608
theorem screenA142000Block04096_04608 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04096 screenA142000Boundary04608 screenA142000Rows04096_04608 :=
  screenA142000Block04096_04352.append screenA142000Block04352_04608

end V8.RealModel.ScreenGrid
