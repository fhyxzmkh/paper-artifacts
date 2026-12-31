import V8Math.ScreenA165100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA165100Rows02560_02592 : List CellEndpoint := [
  ⟨4095336,4343224⟩,
  ⟨4095155,4343053⟩,
  ⟨4094974,4342881⟩,
  ⟨4094793,4342710⟩,
  ⟨4094613,4342539⟩,
  ⟨4094432,4342367⟩,
  ⟨4094252,4342196⟩,
  ⟨4094071,4342025⟩,
  ⟨4093891,4341854⟩,
  ⟨4093710,4341683⟩,
  ⟨4093530,4341512⟩,
  ⟨4093350,4341341⟩,
  ⟨4093169,4341170⟩,
  ⟨4092989,4340999⟩,
  ⟨4092809,4340829⟩,
  ⟨4092629,4340658⟩,
  ⟨4092449,4340487⟩,
  ⟨4092269,4340317⟩,
  ⟨4092090,4340146⟩,
  ⟨4091910,4339976⟩,
  ⟨4091730,4339805⟩,
  ⟨4091551,4339635⟩,
  ⟨4091371,4339465⟩,
  ⟨4091191,4339295⟩,
  ⟨4091012,4339124⟩,
  ⟨4090833,4338954⟩,
  ⟨4090653,4338784⟩,
  ⟨4090474,4338614⟩,
  ⟨4090295,4338444⟩,
  ⟨4090116,4338275⟩,
  ⟨4089937,4338105⟩,
  ⟨4089758,4337935⟩
]

theorem screenA165100Block02560_02592 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02560 screenA165100Boundary02592 screenA165100Rows02560_02592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 2560 screenA165100Rows02560_02592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows02592_02624 : List CellEndpoint := [
  ⟨4089579,4337765⟩,
  ⟨4089400,4337596⟩,
  ⟨4089221,4337426⟩,
  ⟨4089042,4337257⟩,
  ⟨4088864,4337087⟩,
  ⟨4088685,4336918⟩,
  ⟨4088506,4336749⟩,
  ⟨4088328,4336579⟩,
  ⟨4088149,4336410⟩,
  ⟨4087971,4336241⟩,
  ⟨4087793,4336072⟩,
  ⟨4087614,4335903⟩,
  ⟨4087436,4335734⟩,
  ⟨4087258,4335565⟩,
  ⟨4087080,4335396⟩,
  ⟨4086902,4335227⟩,
  ⟨4086724,4335059⟩,
  ⟨4086546,4334890⟩,
  ⟨4086368,4334721⟩,
  ⟨4086190,4334553⟩,
  ⟨4086013,4334384⟩,
  ⟨4085835,4334216⟩,
  ⟨4085658,4334048⟩,
  ⟨4085480,4333879⟩,
  ⟨4085302,4333711⟩,
  ⟨4085125,4333543⟩,
  ⟨4084948,4333375⟩,
  ⟨4084770,4333207⟩,
  ⟨4084593,4333039⟩,
  ⟨4084416,4332871⟩,
  ⟨4084239,4332703⟩,
  ⟨4084062,4332535⟩
]

theorem screenA165100Block02592_02624 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02592 screenA165100Boundary02624 screenA165100Rows02592_02624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 2592 screenA165100Rows02592_02624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows02624_02656 : List CellEndpoint := [
  ⟨4083885,4332367⟩,
  ⟨4083708,4332199⟩,
  ⟨4083531,4332032⟩,
  ⟨4083354,4331864⟩,
  ⟨4083178,4331697⟩,
  ⟨4083001,4331529⟩,
  ⟨4082824,4331362⟩,
  ⟨4082648,4331194⟩,
  ⟨4082471,4331027⟩,
  ⟨4082295,4330860⟩,
  ⟨4082118,4330692⟩,
  ⟨4081942,4330525⟩,
  ⟨4081766,4330358⟩,
  ⟨4081590,4330191⟩,
  ⟨4081413,4330024⟩,
  ⟨4081237,4329857⟩,
  ⟨4081061,4329690⟩,
  ⟨4080885,4329524⟩,
  ⟨4080709,4329357⟩,
  ⟨4080534,4329190⟩,
  ⟨4080358,4329024⟩,
  ⟨4080182,4328857⟩,
  ⟨4080006,4328690⟩,
  ⟨4079831,4328524⟩,
  ⟨4079655,4328358⟩,
  ⟨4079480,4328191⟩,
  ⟨4079304,4328025⟩,
  ⟨4079129,4327859⟩,
  ⟨4078954,4327692⟩,
  ⟨4078778,4327526⟩,
  ⟨4078603,4327360⟩,
  ⟨4078428,4327194⟩
]

theorem screenA165100Block02624_02656 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02624 screenA165100Boundary02656 screenA165100Rows02624_02656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 2624 screenA165100Rows02624_02656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows02656_02688 : List CellEndpoint := [
  ⟨4078253,4327028⟩,
  ⟨4078078,4326862⟩,
  ⟨4077903,4326697⟩,
  ⟨4077728,4326531⟩,
  ⟨4077553,4326365⟩,
  ⟨4077379,4326199⟩,
  ⟨4077204,4326034⟩,
  ⟨4077029,4325868⟩,
  ⟨4076855,4325703⟩,
  ⟨4076680,4325537⟩,
  ⟨4076506,4325372⟩,
  ⟨4076331,4325207⟩,
  ⟨4076157,4325041⟩,
  ⟨4075982,4324876⟩,
  ⟨4075808,4324711⟩,
  ⟨4075634,4324546⟩,
  ⟨4075460,4324381⟩,
  ⟨4075286,4324216⟩,
  ⟨4075112,4324051⟩,
  ⟨4074938,4323886⟩,
  ⟨4074764,4323721⟩,
  ⟨4074590,4323556⟩,
  ⟨4074416,4323392⟩,
  ⟨4074243,4323227⟩,
  ⟨4074069,4323062⟩,
  ⟨4073895,4322898⟩,
  ⟨4073722,4322733⟩,
  ⟨4073548,4322569⟩,
  ⟨4073375,4322405⟩,
  ⟨4073201,4322240⟩,
  ⟨4073028,4322076⟩,
  ⟨4072855,4321912⟩
]

theorem screenA165100Block02656_02688 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02656 screenA165100Boundary02688 screenA165100Rows02656_02688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 2656 screenA165100Rows02656_02688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows02688_02720 : List CellEndpoint := [
  ⟨4072682,4321748⟩,
  ⟨4072509,4321583⟩,
  ⟨4072335,4321419⟩,
  ⟨4072162,4321255⟩,
  ⟨4071989,4321091⟩,
  ⟨4071817,4320928⟩,
  ⟨4071644,4320764⟩,
  ⟨4071471,4320600⟩,
  ⟨4071298,4320436⟩,
  ⟨4071125,4320273⟩,
  ⟨4070953,4320109⟩,
  ⟨4070780,4319945⟩,
  ⟨4070608,4319782⟩,
  ⟨4070435,4319618⟩,
  ⟨4070263,4319455⟩,
  ⟨4070091,4319292⟩,
  ⟨4069918,4319128⟩,
  ⟨4069746,4318965⟩,
  ⟨4069574,4318802⟩,
  ⟨4069402,4318639⟩,
  ⟨4069230,4318476⟩,
  ⟨4069058,4318313⟩,
  ⟨4068886,4318150⟩,
  ⟨4068714,4317987⟩,
  ⟨4068542,4317824⟩,
  ⟨4068370,4317661⟩,
  ⟨4068199,4317499⟩,
  ⟨4068027,4317336⟩,
  ⟨4067855,4317173⟩,
  ⟨4067684,4317011⟩,
  ⟨4067512,4316848⟩,
  ⟨4067341,4316686⟩
]

theorem screenA165100Block02688_02720 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02688 screenA165100Boundary02720 screenA165100Rows02688_02720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 2688 screenA165100Rows02688_02720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows02720_02752 : List CellEndpoint := [
  ⟨4067169,4316523⟩,
  ⟨4066998,4316361⟩,
  ⟨4066827,4316199⟩,
  ⟨4066656,4316037⟩,
  ⟨4066484,4315874⟩,
  ⟨4066313,4315712⟩,
  ⟨4066142,4315550⟩,
  ⟨4065971,4315388⟩,
  ⟨4065800,4315226⟩,
  ⟨4065630,4315064⟩,
  ⟨4065459,4314902⟩,
  ⟨4065288,4314740⟩,
  ⟨4065117,4314579⟩,
  ⟨4064947,4314417⟩,
  ⟨4064776,4314255⟩,
  ⟨4064606,4314094⟩,
  ⟨4064435,4313932⟩,
  ⟨4064265,4313771⟩,
  ⟨4064094,4313609⟩,
  ⟨4063924,4313448⟩,
  ⟨4063754,4313287⟩,
  ⟨4063583,4313125⟩,
  ⟨4063413,4312964⟩,
  ⟨4063243,4312803⟩,
  ⟨4063073,4312642⟩,
  ⟨4062903,4312481⟩,
  ⟨4062733,4312320⟩,
  ⟨4062563,4312159⟩,
  ⟨4062394,4311998⟩,
  ⟨4062224,4311837⟩,
  ⟨4062054,4311676⟩,
  ⟨4061885,4311515⟩
]

theorem screenA165100Block02720_02752 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02720 screenA165100Boundary02752 screenA165100Rows02720_02752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 2720 screenA165100Rows02720_02752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows02752_02784 : List CellEndpoint := [
  ⟨4061715,4311355⟩,
  ⟨4061545,4311194⟩,
  ⟨4061376,4311033⟩,
  ⟨4061207,4310873⟩,
  ⟨4061037,4310712⟩,
  ⟨4060868,4310552⟩,
  ⟨4060699,4310392⟩,
  ⟨4060529,4310231⟩,
  ⟨4060360,4310071⟩,
  ⟨4060191,4309911⟩,
  ⟨4060022,4309751⟩,
  ⟨4059853,4309591⟩,
  ⟨4059684,4309431⟩,
  ⟨4059515,4309270⟩,
  ⟨4059346,4309111⟩,
  ⟨4059178,4308951⟩,
  ⟨4059009,4308791⟩,
  ⟨4058840,4308631⟩,
  ⟨4058672,4308471⟩,
  ⟨4058503,4308312⟩,
  ⟨4058335,4308152⟩,
  ⟨4058166,4307992⟩,
  ⟨4057998,4307833⟩,
  ⟨4057830,4307673⟩,
  ⟨4057661,4307514⟩,
  ⟨4057493,4307354⟩,
  ⟨4057325,4307195⟩,
  ⟨4057157,4307036⟩,
  ⟨4056989,4306877⟩,
  ⟨4056821,4306717⟩,
  ⟨4056653,4306558⟩,
  ⟨4056485,4306399⟩
]

theorem screenA165100Block02752_02784 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02752 screenA165100Boundary02784 screenA165100Rows02752_02784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 2752 screenA165100Rows02752_02784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows02784_02816 : List CellEndpoint := [
  ⟨4056317,4306240⟩,
  ⟨4056149,4306081⟩,
  ⟨4055981,4305922⟩,
  ⟨4055814,4305763⟩,
  ⟨4055646,4305605⟩,
  ⟨4055479,4305446⟩,
  ⟨4055311,4305287⟩,
  ⟨4055144,4305129⟩,
  ⟨4054976,4304970⟩,
  ⟨4054809,4304811⟩,
  ⟨4054642,4304653⟩,
  ⟨4054474,4304494⟩,
  ⟨4054307,4304336⟩,
  ⟨4054140,4304178⟩,
  ⟨4053973,4304019⟩,
  ⟨4053806,4303861⟩,
  ⟨4053639,4303703⟩,
  ⟨4053472,4303545⟩,
  ⟨4053305,4303387⟩,
  ⟨4053138,4303229⟩,
  ⟨4052971,4303071⟩,
  ⟨4052805,4302913⟩,
  ⟨4052638,4302755⟩,
  ⟨4052471,4302597⟩,
  ⟨4052305,4302439⟩,
  ⟨4052138,4302281⟩,
  ⟨4051972,4302124⟩,
  ⟨4051806,4301966⟩,
  ⟨4051639,4301809⟩,
  ⟨4051473,4301651⟩,
  ⟨4051307,4301494⟩,
  ⟨4051140,4301336⟩
]

theorem screenA165100Block02784_02816 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02784 screenA165100Boundary02816 screenA165100Rows02784_02816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 2784 screenA165100Rows02784_02816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows02816_02848 : List CellEndpoint := [
  ⟨4050974,4301179⟩,
  ⟨4050808,4301021⟩,
  ⟨4050642,4300864⟩,
  ⟨4050476,4300707⟩,
  ⟨4050310,4300550⟩,
  ⟨4050144,4300393⟩,
  ⟨4049979,4300235⟩,
  ⟨4049813,4300078⟩,
  ⟨4049647,4299921⟩,
  ⟨4049481,4299765⟩,
  ⟨4049316,4299608⟩,
  ⟨4049150,4299451⟩,
  ⟨4048985,4299294⟩,
  ⟨4048819,4299137⟩,
  ⟨4048654,4298981⟩,
  ⟨4048489,4298824⟩,
  ⟨4048323,4298667⟩,
  ⟨4048158,4298511⟩,
  ⟨4047993,4298354⟩,
  ⟨4047828,4298198⟩,
  ⟨4047663,4298042⟩,
  ⟨4047498,4297885⟩,
  ⟨4047333,4297729⟩,
  ⟨4047168,4297573⟩,
  ⟨4047003,4297417⟩,
  ⟨4046838,4297261⟩,
  ⟨4046673,4297104⟩,
  ⟨4046509,4296948⟩,
  ⟨4046344,4296792⟩,
  ⟨4046179,4296637⟩,
  ⟨4046015,4296481⟩,
  ⟨4045850,4296325⟩
]

theorem screenA165100Block02816_02848 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02816 screenA165100Boundary02848 screenA165100Rows02816_02848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 2816 screenA165100Rows02816_02848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows02848_02880 : List CellEndpoint := [
  ⟨4045686,4296169⟩,
  ⟨4045521,4296013⟩,
  ⟨4045357,4295858⟩,
  ⟨4045193,4295702⟩,
  ⟨4045028,4295546⟩,
  ⟨4044864,4295391⟩,
  ⟨4044700,4295235⟩,
  ⟨4044536,4295080⟩,
  ⟨4044372,4294925⟩,
  ⟨4044208,4294769⟩,
  ⟨4044044,4294614⟩,
  ⟨4043880,4294459⟩,
  ⟨4043716,4294304⟩,
  ⟨4043552,4294148⟩,
  ⟨4043389,4293993⟩,
  ⟨4043225,4293838⟩,
  ⟨4043061,4293683⟩,
  ⟨4042898,4293528⟩,
  ⟨4042734,4293373⟩,
  ⟨4042571,4293219⟩,
  ⟨4042407,4293064⟩,
  ⟨4042244,4292909⟩,
  ⟨4042081,4292754⟩,
  ⟨4041917,4292600⟩,
  ⟨4041754,4292445⟩,
  ⟨4041591,4292291⟩,
  ⟨4041428,4292136⟩,
  ⟨4041265,4291982⟩,
  ⟨4041102,4291827⟩,
  ⟨4040939,4291673⟩,
  ⟨4040776,4291519⟩,
  ⟨4040613,4291364⟩
]

theorem screenA165100Block02848_02880 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02848 screenA165100Boundary02880 screenA165100Rows02848_02880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 2848 screenA165100Rows02848_02880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows02880_02912 : List CellEndpoint := [
  ⟨4040450,4291210⟩,
  ⟨4040287,4291056⟩,
  ⟨4040124,4290902⟩,
  ⟨4039962,4290748⟩,
  ⟨4039799,4290594⟩,
  ⟨4039637,4290440⟩,
  ⟨4039474,4290286⟩,
  ⟨4039312,4290132⟩,
  ⟨4039149,4289978⟩,
  ⟨4038987,4289824⟩,
  ⟨4038825,4289671⟩,
  ⟨4038662,4289517⟩,
  ⟨4038500,4289363⟩,
  ⟨4038338,4289210⟩,
  ⟨4038176,4289056⟩,
  ⟨4038014,4288903⟩,
  ⟨4037852,4288749⟩,
  ⟨4037690,4288596⟩,
  ⟨4037528,4288443⟩,
  ⟨4037366,4288289⟩,
  ⟨4037204,4288136⟩,
  ⟨4037042,4287983⟩,
  ⟨4036881,4287830⟩,
  ⟨4036719,4287677⟩,
  ⟨4036557,4287524⟩,
  ⟨4036396,4287371⟩,
  ⟨4036234,4287218⟩,
  ⟨4036073,4287065⟩,
  ⟨4035911,4286912⟩,
  ⟨4035750,4286759⟩,
  ⟨4035589,4286606⟩,
  ⟨4035427,4286453⟩
]

theorem screenA165100Block02880_02912 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02880 screenA165100Boundary02912 screenA165100Rows02880_02912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 2880 screenA165100Rows02880_02912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows02912_02944 : List CellEndpoint := [
  ⟨4035266,4286301⟩,
  ⟨4035105,4286148⟩,
  ⟨4034944,4285996⟩,
  ⟨4034783,4285843⟩,
  ⟨4034622,4285691⟩,
  ⟨4034461,4285538⟩,
  ⟨4034300,4285386⟩,
  ⟨4034139,4285233⟩,
  ⟨4033978,4285081⟩,
  ⟨4033817,4284929⟩,
  ⟨4033657,4284777⟩,
  ⟨4033496,4284624⟩,
  ⟨4033335,4284472⟩,
  ⟨4033175,4284320⟩,
  ⟨4033014,4284168⟩,
  ⟨4032854,4284016⟩,
  ⟨4032693,4283864⟩,
  ⟨4032533,4283713⟩,
  ⟨4032372,4283561⟩,
  ⟨4032212,4283409⟩,
  ⟨4032052,4283257⟩,
  ⟨4031892,4283106⟩,
  ⟨4031732,4282954⟩,
  ⟨4031572,4282802⟩,
  ⟨4031411,4282651⟩,
  ⟨4031251,4282499⟩,
  ⟨4031092,4282348⟩,
  ⟨4030932,4282196⟩,
  ⟨4030772,4282045⟩,
  ⟨4030612,4281894⟩,
  ⟨4030452,4281742⟩,
  ⟨4030293,4281591⟩
]

theorem screenA165100Block02912_02944 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02912 screenA165100Boundary02944 screenA165100Rows02912_02944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 2912 screenA165100Rows02912_02944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows02944_02976 : List CellEndpoint := [
  ⟨4030133,4281440⟩,
  ⟨4029973,4281289⟩,
  ⟨4029814,4281138⟩,
  ⟨4029654,4280987⟩,
  ⟨4029495,4280836⟩,
  ⟨4029335,4280685⟩,
  ⟨4029176,4280534⟩,
  ⟨4029017,4280383⟩,
  ⟨4028857,4280232⟩,
  ⟨4028698,4280082⟩,
  ⟨4028539,4279931⟩,
  ⟨4028380,4279780⟩,
  ⟨4028221,4279630⟩,
  ⟨4028062,4279479⟩,
  ⟨4027903,4279329⟩,
  ⟨4027744,4279178⟩,
  ⟨4027585,4279028⟩,
  ⟨4027426,4278877⟩,
  ⟨4027267,4278727⟩,
  ⟨4027109,4278577⟩,
  ⟨4026950,4278426⟩,
  ⟨4026791,4278276⟩,
  ⟨4026633,4278126⟩,
  ⟨4026474,4277976⟩,
  ⟨4026316,4277826⟩,
  ⟨4026157,4277676⟩,
  ⟨4025999,4277526⟩,
  ⟨4025840,4277376⟩,
  ⟨4025682,4277226⟩,
  ⟨4025524,4277076⟩,
  ⟨4025366,4276926⟩,
  ⟨4025207,4276777⟩
]

theorem screenA165100Block02944_02976 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02944 screenA165100Boundary02976 screenA165100Rows02944_02976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 2944 screenA165100Rows02944_02976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows02976_03008 : List CellEndpoint := [
  ⟨4025049,4276627⟩,
  ⟨4024891,4276477⟩,
  ⟨4024733,4276328⟩,
  ⟨4024575,4276178⟩,
  ⟨4024417,4276029⟩,
  ⟨4024259,4275879⟩,
  ⟨4024102,4275730⟩,
  ⟨4023944,4275580⟩,
  ⟨4023786,4275431⟩,
  ⟨4023628,4275282⟩,
  ⟨4023471,4275132⟩,
  ⟨4023313,4274983⟩,
  ⟨4023156,4274834⟩,
  ⟨4022998,4274685⟩,
  ⟨4022841,4274536⟩,
  ⟨4022683,4274387⟩,
  ⟨4022526,4274238⟩,
  ⟨4022369,4274089⟩,
  ⟨4022211,4273940⟩,
  ⟨4022054,4273791⟩,
  ⟨4021897,4273643⟩,
  ⟨4021740,4273494⟩,
  ⟨4021583,4273345⟩,
  ⟨4021426,4273196⟩,
  ⟨4021269,4273048⟩,
  ⟨4021112,4272899⟩,
  ⟨4020955,4272751⟩,
  ⟨4020798,4272602⟩,
  ⟨4020641,4272454⟩,
  ⟨4020484,4272305⟩,
  ⟨4020328,4272157⟩,
  ⟨4020171,4272009⟩
]

theorem screenA165100Block02976_03008 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02976 screenA165100Boundary03008 screenA165100Rows02976_03008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 2976 screenA165100Rows02976_03008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows03008_03040 : List CellEndpoint := [
  ⟨4020014,4271860⟩,
  ⟨4019858,4271712⟩,
  ⟨4019701,4271564⟩,
  ⟨4019545,4271416⟩,
  ⟨4019388,4271268⟩,
  ⟨4019232,4271120⟩,
  ⟨4019076,4270972⟩,
  ⟨4018919,4270824⟩,
  ⟨4018763,4270676⟩,
  ⟨4018607,4270528⟩,
  ⟨4018451,4270380⟩,
  ⟨4018295,4270233⟩,
  ⟨4018139,4270085⟩,
  ⟨4017983,4269937⟩,
  ⟨4017827,4269790⟩,
  ⟨4017671,4269642⟩,
  ⟨4017515,4269494⟩,
  ⟨4017359,4269347⟩,
  ⟨4017203,4269199⟩,
  ⟨4017048,4269052⟩,
  ⟨4016892,4268905⟩,
  ⟨4016736,4268757⟩,
  ⟨4016581,4268610⟩,
  ⟨4016425,4268463⟩,
  ⟨4016270,4268316⟩,
  ⟨4016114,4268168⟩,
  ⟨4015959,4268021⟩,
  ⟨4015803,4267874⟩,
  ⟨4015648,4267727⟩,
  ⟨4015493,4267580⟩,
  ⟨4015337,4267433⟩,
  ⟨4015182,4267286⟩
]

theorem screenA165100Block03008_03040 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03008 screenA165100Boundary03040 screenA165100Rows03008_03040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 3008 screenA165100Rows03008_03040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows03040_03072 : List CellEndpoint := [
  ⟨4015027,4267140⟩,
  ⟨4014872,4266993⟩,
  ⟨4014717,4266846⟩,
  ⟨4014562,4266699⟩,
  ⟨4014407,4266553⟩,
  ⟨4014252,4266406⟩,
  ⟨4014097,4266259⟩,
  ⟨4013942,4266113⟩,
  ⟨4013788,4265966⟩,
  ⟨4013633,4265820⟩,
  ⟨4013478,4265674⟩,
  ⟨4013324,4265527⟩,
  ⟨4013169,4265381⟩,
  ⟨4013014,4265235⟩,
  ⟨4012860,4265088⟩,
  ⟨4012705,4264942⟩,
  ⟨4012551,4264796⟩,
  ⟨4012397,4264650⟩,
  ⟨4012242,4264504⟩,
  ⟨4012088,4264358⟩,
  ⟨4011934,4264212⟩,
  ⟨4011780,4264066⟩,
  ⟨4011626,4263920⟩,
  ⟨4011471,4263774⟩,
  ⟨4011317,4263628⟩,
  ⟨4011163,4263483⟩,
  ⟨4011009,4263337⟩,
  ⟨4010855,4263191⟩,
  ⟨4010702,4263046⟩,
  ⟨4010548,4262900⟩,
  ⟨4010394,4262755⟩,
  ⟨4010240,4262609⟩
]

theorem screenA165100Block03040_03072 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03040 screenA165100Boundary03072 screenA165100Rows03040_03072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 3040 screenA165100Rows03040_03072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows02560_02624 : List CellEndpoint := screenA165100Rows02560_02592++screenA165100Rows02592_02624
theorem screenA165100Block02560_02624 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02560 screenA165100Boundary02624 screenA165100Rows02560_02624 :=
  screenA165100Block02560_02592.append screenA165100Block02592_02624

def screenA165100Rows02624_02688 : List CellEndpoint := screenA165100Rows02624_02656++screenA165100Rows02656_02688
theorem screenA165100Block02624_02688 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02624 screenA165100Boundary02688 screenA165100Rows02624_02688 :=
  screenA165100Block02624_02656.append screenA165100Block02656_02688

def screenA165100Rows02560_02688 : List CellEndpoint := screenA165100Rows02560_02624++screenA165100Rows02624_02688
theorem screenA165100Block02560_02688 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02560 screenA165100Boundary02688 screenA165100Rows02560_02688 :=
  screenA165100Block02560_02624.append screenA165100Block02624_02688

def screenA165100Rows02688_02752 : List CellEndpoint := screenA165100Rows02688_02720++screenA165100Rows02720_02752
theorem screenA165100Block02688_02752 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02688 screenA165100Boundary02752 screenA165100Rows02688_02752 :=
  screenA165100Block02688_02720.append screenA165100Block02720_02752

def screenA165100Rows02752_02816 : List CellEndpoint := screenA165100Rows02752_02784++screenA165100Rows02784_02816
theorem screenA165100Block02752_02816 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02752 screenA165100Boundary02816 screenA165100Rows02752_02816 :=
  screenA165100Block02752_02784.append screenA165100Block02784_02816

def screenA165100Rows02688_02816 : List CellEndpoint := screenA165100Rows02688_02752++screenA165100Rows02752_02816
theorem screenA165100Block02688_02816 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02688 screenA165100Boundary02816 screenA165100Rows02688_02816 :=
  screenA165100Block02688_02752.append screenA165100Block02752_02816

def screenA165100Rows02560_02816 : List CellEndpoint := screenA165100Rows02560_02688++screenA165100Rows02688_02816
theorem screenA165100Block02560_02816 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02560 screenA165100Boundary02816 screenA165100Rows02560_02816 :=
  screenA165100Block02560_02688.append screenA165100Block02688_02816

def screenA165100Rows02816_02880 : List CellEndpoint := screenA165100Rows02816_02848++screenA165100Rows02848_02880
theorem screenA165100Block02816_02880 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02816 screenA165100Boundary02880 screenA165100Rows02816_02880 :=
  screenA165100Block02816_02848.append screenA165100Block02848_02880

def screenA165100Rows02880_02944 : List CellEndpoint := screenA165100Rows02880_02912++screenA165100Rows02912_02944
theorem screenA165100Block02880_02944 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02880 screenA165100Boundary02944 screenA165100Rows02880_02944 :=
  screenA165100Block02880_02912.append screenA165100Block02912_02944

def screenA165100Rows02816_02944 : List CellEndpoint := screenA165100Rows02816_02880++screenA165100Rows02880_02944
theorem screenA165100Block02816_02944 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02816 screenA165100Boundary02944 screenA165100Rows02816_02944 :=
  screenA165100Block02816_02880.append screenA165100Block02880_02944

def screenA165100Rows02944_03008 : List CellEndpoint := screenA165100Rows02944_02976++screenA165100Rows02976_03008
theorem screenA165100Block02944_03008 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02944 screenA165100Boundary03008 screenA165100Rows02944_03008 :=
  screenA165100Block02944_02976.append screenA165100Block02976_03008

def screenA165100Rows03008_03072 : List CellEndpoint := screenA165100Rows03008_03040++screenA165100Rows03040_03072
theorem screenA165100Block03008_03072 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03008 screenA165100Boundary03072 screenA165100Rows03008_03072 :=
  screenA165100Block03008_03040.append screenA165100Block03040_03072

def screenA165100Rows02944_03072 : List CellEndpoint := screenA165100Rows02944_03008++screenA165100Rows03008_03072
theorem screenA165100Block02944_03072 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02944 screenA165100Boundary03072 screenA165100Rows02944_03072 :=
  screenA165100Block02944_03008.append screenA165100Block03008_03072

def screenA165100Rows02816_03072 : List CellEndpoint := screenA165100Rows02816_02944++screenA165100Rows02944_03072
theorem screenA165100Block02816_03072 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02816 screenA165100Boundary03072 screenA165100Rows02816_03072 :=
  screenA165100Block02816_02944.append screenA165100Block02944_03072

def screenA165100Rows02560_03072 : List CellEndpoint := screenA165100Rows02560_02816++screenA165100Rows02816_03072
theorem screenA165100Block02560_03072 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02560 screenA165100Boundary03072 screenA165100Rows02560_03072 :=
  screenA165100Block02560_02816.append screenA165100Block02816_03072

end V8.RealModel.ScreenGrid
