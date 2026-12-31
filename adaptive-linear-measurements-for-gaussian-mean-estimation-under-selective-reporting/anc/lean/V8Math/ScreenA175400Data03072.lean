import V8Math.ScreenA175400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA175400Rows03072_03104 : List CellEndpoint := [
  ⟨4024598,4276195⟩,
  ⟨4024445,4276050⟩,
  ⟨4024292,4275905⟩,
  ⟨4024139,4275760⟩,
  ⟨4023985,4275615⟩,
  ⟨4023833,4275470⟩,
  ⟨4023680,4275326⟩,
  ⟨4023527,4275181⟩,
  ⟨4023374,4275036⟩,
  ⟨4023221,4274892⟩,
  ⟨4023068,4274747⟩,
  ⟨4022916,4274602⟩,
  ⟨4022763,4274458⟩,
  ⟨4022610,4274313⟩,
  ⟨4022458,4274169⟩,
  ⟨4022305,4274025⟩,
  ⟨4022153,4273880⟩,
  ⟨4022000,4273736⟩,
  ⟨4021848,4273592⟩,
  ⟨4021696,4273447⟩,
  ⟨4021543,4273303⟩,
  ⟨4021391,4273159⟩,
  ⟨4021239,4273015⟩,
  ⟨4021087,4272871⟩,
  ⟨4020934,4272727⟩,
  ⟨4020782,4272583⟩,
  ⟨4020630,4272439⟩,
  ⟨4020478,4272295⟩,
  ⟨4020326,4272151⟩,
  ⟨4020174,4272007⟩,
  ⟨4020023,4271864⟩,
  ⟨4019871,4271720⟩
]

theorem screenA175400Block03072_03104 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03072 screenA175400Boundary03104 screenA175400Rows03072_03104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 3072 screenA175400Rows03072_03104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows03104_03136 : List CellEndpoint := [
  ⟨4019719,4271576⟩,
  ⟨4019567,4271433⟩,
  ⟨4019416,4271289⟩,
  ⟨4019264,4271146⟩,
  ⟨4019112,4271002⟩,
  ⟨4018961,4270859⟩,
  ⟨4018809,4270715⟩,
  ⟨4018658,4270572⟩,
  ⟨4018506,4270428⟩,
  ⟨4018355,4270285⟩,
  ⟨4018204,4270142⟩,
  ⟨4018052,4269999⟩,
  ⟨4017901,4269855⟩,
  ⟨4017750,4269712⟩,
  ⟨4017599,4269569⟩,
  ⟨4017447,4269426⟩,
  ⟨4017296,4269283⟩,
  ⟨4017145,4269140⟩,
  ⟨4016994,4268997⟩,
  ⟨4016843,4268854⟩,
  ⟨4016692,4268711⟩,
  ⟨4016542,4268569⟩,
  ⟨4016391,4268426⟩,
  ⟨4016240,4268283⟩,
  ⟨4016089,4268141⟩,
  ⟨4015939,4267998⟩,
  ⟨4015788,4267855⟩,
  ⟨4015637,4267713⟩,
  ⟨4015487,4267570⟩,
  ⟨4015336,4267428⟩,
  ⟨4015186,4267285⟩,
  ⟨4015035,4267143⟩
]

theorem screenA175400Block03104_03136 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03104 screenA175400Boundary03136 screenA175400Rows03104_03136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 3104 screenA175400Rows03104_03136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows03136_03168 : List CellEndpoint := [
  ⟨4014885,4267001⟩,
  ⟨4014735,4266858⟩,
  ⟨4014584,4266716⟩,
  ⟨4014434,4266574⟩,
  ⟨4014284,4266432⟩,
  ⟨4014134,4266289⟩,
  ⟨4013983,4266147⟩,
  ⟨4013833,4266005⟩,
  ⟨4013683,4265863⟩,
  ⟨4013533,4265721⟩,
  ⟨4013383,4265579⟩,
  ⟨4013233,4265437⟩,
  ⟨4013083,4265296⟩,
  ⟨4012934,4265154⟩,
  ⟨4012784,4265012⟩,
  ⟨4012634,4264870⟩,
  ⟨4012484,4264728⟩,
  ⟨4012335,4264587⟩,
  ⟨4012185,4264445⟩,
  ⟨4012035,4264304⟩,
  ⟨4011886,4264162⟩,
  ⟨4011736,4264021⟩,
  ⟨4011587,4263879⟩,
  ⟨4011437,4263738⟩,
  ⟨4011288,4263596⟩,
  ⟨4011139,4263455⟩,
  ⟨4010989,4263314⟩,
  ⟨4010840,4263172⟩,
  ⟨4010691,4263031⟩,
  ⟨4010542,4262890⟩,
  ⟨4010393,4262749⟩,
  ⟨4010244,4262608⟩
]

theorem screenA175400Block03136_03168 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03136 screenA175400Boundary03168 screenA175400Rows03136_03168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 3136 screenA175400Rows03136_03168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows03168_03200 : List CellEndpoint := [
  ⟨4010095,4262467⟩,
  ⟨4009946,4262326⟩,
  ⟨4009797,4262185⟩,
  ⟨4009648,4262044⟩,
  ⟨4009499,4261903⟩,
  ⟨4009350,4261762⟩,
  ⟨4009201,4261621⟩,
  ⟨4009053,4261481⟩,
  ⟨4008904,4261340⟩,
  ⟨4008755,4261199⟩,
  ⟨4008607,4261058⟩,
  ⟨4008458,4260918⟩,
  ⟨4008309,4260777⟩,
  ⟨4008161,4260637⟩,
  ⟨4008012,4260496⟩,
  ⟨4007864,4260356⟩,
  ⟨4007716,4260215⟩,
  ⟨4007567,4260075⟩,
  ⟨4007419,4259935⟩,
  ⟨4007271,4259794⟩,
  ⟨4007123,4259654⟩,
  ⟨4006974,4259514⟩,
  ⟨4006826,4259374⟩,
  ⟨4006678,4259234⟩,
  ⟨4006530,4259094⟩,
  ⟨4006382,4258954⟩,
  ⟨4006234,4258814⟩,
  ⟨4006086,4258674⟩,
  ⟨4005938,4258534⟩,
  ⟨4005791,4258394⟩,
  ⟨4005643,4258254⟩,
  ⟨4005495,4258114⟩
]

theorem screenA175400Block03168_03200 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03168 screenA175400Boundary03200 screenA175400Rows03168_03200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 3168 screenA175400Rows03168_03200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows03200_03232 : List CellEndpoint := [
  ⟨4005347,4257974⟩,
  ⟨4005200,4257835⟩,
  ⟨4005052,4257695⟩,
  ⟨4004905,4257555⟩,
  ⟨4004757,4257416⟩,
  ⟨4004609,4257276⟩,
  ⟨4004462,4257136⟩,
  ⟨4004315,4256997⟩,
  ⟨4004167,4256858⟩,
  ⟨4004020,4256718⟩,
  ⟨4003873,4256579⟩,
  ⟨4003725,4256439⟩,
  ⟨4003578,4256300⟩,
  ⟨4003431,4256161⟩,
  ⟨4003284,4256022⟩,
  ⟨4003137,4255882⟩,
  ⟨4002990,4255743⟩,
  ⟨4002843,4255604⟩,
  ⟨4002696,4255465⟩,
  ⟨4002549,4255326⟩,
  ⟨4002402,4255187⟩,
  ⟨4002255,4255048⟩,
  ⟨4002108,4254909⟩,
  ⟨4001961,4254770⟩,
  ⟨4001815,4254631⟩,
  ⟨4001668,4254493⟩,
  ⟨4001521,4254354⟩,
  ⟨4001375,4254215⟩,
  ⟨4001228,4254077⟩,
  ⟨4001082,4253938⟩,
  ⟨4000935,4253799⟩,
  ⟨4000789,4253661⟩
]

theorem screenA175400Block03200_03232 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03200 screenA175400Boundary03232 screenA175400Rows03200_03232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 3200 screenA175400Rows03200_03232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows03232_03264 : List CellEndpoint := [
  ⟨4000642,4253522⟩,
  ⟨4000496,4253384⟩,
  ⟨4000350,4253245⟩,
  ⟨4000203,4253107⟩,
  ⟨4000057,4252969⟩,
  ⟨3999911,4252830⟩,
  ⟨3999765,4252692⟩,
  ⟨3999619,4252554⟩,
  ⟨3999473,4252415⟩,
  ⟨3999327,4252277⟩,
  ⟨3999181,4252139⟩,
  ⟨3999035,4252001⟩,
  ⟨3998889,4251863⟩,
  ⟨3998743,4251725⟩,
  ⟨3998597,4251587⟩,
  ⟨3998451,4251449⟩,
  ⟨3998305,4251311⟩,
  ⟨3998160,4251173⟩,
  ⟨3998014,4251035⟩,
  ⟨3997868,4250898⟩,
  ⟨3997723,4250760⟩,
  ⟨3997577,4250622⟩,
  ⟨3997432,4250484⟩,
  ⟨3997286,4250347⟩,
  ⟨3997141,4250209⟩,
  ⟨3996995,4250072⟩,
  ⟨3996850,4249934⟩,
  ⟨3996705,4249797⟩,
  ⟨3996560,4249659⟩,
  ⟨3996414,4249522⟩,
  ⟨3996269,4249384⟩,
  ⟨3996124,4249247⟩
]

theorem screenA175400Block03232_03264 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03232 screenA175400Boundary03264 screenA175400Rows03232_03264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 3232 screenA175400Rows03232_03264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows03264_03296 : List CellEndpoint := [
  ⟨3995979,4249110⟩,
  ⟨3995834,4248973⟩,
  ⟨3995689,4248835⟩,
  ⟨3995544,4248698⟩,
  ⟨3995399,4248561⟩,
  ⟨3995254,4248424⟩,
  ⟨3995109,4248287⟩,
  ⟨3994964,4248150⟩,
  ⟨3994819,4248013⟩,
  ⟨3994675,4247876⟩,
  ⟨3994530,4247739⟩,
  ⟨3994385,4247602⟩,
  ⟨3994240,4247465⟩,
  ⟨3994096,4247328⟩,
  ⟨3993951,4247192⟩,
  ⟨3993807,4247055⟩,
  ⟨3993662,4246918⟩,
  ⟨3993518,4246782⟩,
  ⟨3993373,4246645⟩,
  ⟨3993229,4246508⟩,
  ⟨3993085,4246372⟩,
  ⟨3992940,4246235⟩,
  ⟨3992796,4246099⟩,
  ⟨3992652,4245962⟩,
  ⟨3992508,4245826⟩,
  ⟨3992364,4245690⟩,
  ⟨3992220,4245553⟩,
  ⟨3992076,4245417⟩,
  ⟨3991932,4245281⟩,
  ⟨3991788,4245145⟩,
  ⟨3991644,4245009⟩,
  ⟨3991500,4244872⟩
]

theorem screenA175400Block03264_03296 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03264 screenA175400Boundary03296 screenA175400Rows03264_03296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 3264 screenA175400Rows03264_03296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows03296_03328 : List CellEndpoint := [
  ⟨3991356,4244736⟩,
  ⟨3991212,4244600⟩,
  ⟨3991068,4244464⟩,
  ⟨3990924,4244328⟩,
  ⟨3990781,4244192⟩,
  ⟨3990637,4244056⟩,
  ⟨3990493,4243921⟩,
  ⟨3990350,4243785⟩,
  ⟨3990206,4243649⟩,
  ⟨3990063,4243513⟩,
  ⟨3989919,4243377⟩,
  ⟨3989776,4243242⟩,
  ⟨3989633,4243106⟩,
  ⟨3989489,4242971⟩,
  ⟨3989346,4242835⟩,
  ⟨3989203,4242699⟩,
  ⟨3989059,4242564⟩,
  ⟨3988916,4242429⟩,
  ⟨3988773,4242293⟩,
  ⟨3988630,4242158⟩,
  ⟨3988487,4242022⟩,
  ⟨3988344,4241887⟩,
  ⟨3988201,4241752⟩,
  ⟨3988058,4241617⟩,
  ⟨3987915,4241481⟩,
  ⟨3987772,4241346⟩,
  ⟨3987629,4241211⟩,
  ⟨3987486,4241076⟩,
  ⟨3987343,4240941⟩,
  ⟨3987201,4240806⟩,
  ⟨3987058,4240671⟩,
  ⟨3986915,4240536⟩
]

theorem screenA175400Block03296_03328 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03296 screenA175400Boundary03328 screenA175400Rows03296_03328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 3296 screenA175400Rows03296_03328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows03328_03360 : List CellEndpoint := [
  ⟨3986773,4240401⟩,
  ⟨3986630,4240266⟩,
  ⟨3986488,4240131⟩,
  ⟨3986345,4239997⟩,
  ⟨3986203,4239862⟩,
  ⟨3986060,4239727⟩,
  ⟨3985918,4239592⟩,
  ⟨3985775,4239458⟩,
  ⟨3985633,4239323⟩,
  ⟨3985491,4239189⟩,
  ⟨3985349,4239054⟩,
  ⟨3985206,4238920⟩,
  ⟨3985064,4238785⟩,
  ⟨3984922,4238651⟩,
  ⟨3984780,4238516⟩,
  ⟨3984638,4238382⟩,
  ⟨3984496,4238248⟩,
  ⟨3984354,4238113⟩,
  ⟨3984212,4237979⟩,
  ⟨3984070,4237845⟩,
  ⟨3983928,4237711⟩,
  ⟨3983786,4237576⟩,
  ⟨3983645,4237442⟩,
  ⟨3983503,4237308⟩,
  ⟨3983361,4237174⟩,
  ⟨3983219,4237040⟩,
  ⟨3983078,4236906⟩,
  ⟨3982936,4236772⟩,
  ⟨3982795,4236639⟩,
  ⟨3982653,4236505⟩,
  ⟨3982512,4236371⟩,
  ⟨3982370,4236237⟩
]

theorem screenA175400Block03328_03360 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03328 screenA175400Boundary03360 screenA175400Rows03328_03360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 3328 screenA175400Rows03328_03360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows03360_03392 : List CellEndpoint := [
  ⟨3982229,4236103⟩,
  ⟨3982087,4235970⟩,
  ⟨3981946,4235836⟩,
  ⟨3981805,4235702⟩,
  ⟨3981664,4235569⟩,
  ⟨3981522,4235435⟩,
  ⟨3981381,4235302⟩,
  ⟨3981240,4235168⟩,
  ⟨3981099,4235035⟩,
  ⟨3980958,4234901⟩,
  ⟨3980817,4234768⟩,
  ⟨3980676,4234634⟩,
  ⟨3980535,4234501⟩,
  ⟨3980394,4234368⟩,
  ⟨3980253,4234235⟩,
  ⟨3980112,4234101⟩,
  ⟨3979971,4233968⟩,
  ⟨3979830,4233835⟩,
  ⟨3979690,4233702⟩,
  ⟨3979549,4233569⟩,
  ⟨3979408,4233436⟩,
  ⟨3979268,4233303⟩,
  ⟨3979127,4233170⟩,
  ⟨3978987,4233037⟩,
  ⟨3978846,4232904⟩,
  ⟨3978706,4232771⟩,
  ⟨3978565,4232639⟩,
  ⟨3978425,4232506⟩,
  ⟨3978284,4232373⟩,
  ⟨3978144,4232240⟩,
  ⟨3978004,4232108⟩,
  ⟨3977863,4231975⟩
]

theorem screenA175400Block03360_03392 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03360 screenA175400Boundary03392 screenA175400Rows03360_03392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 3360 screenA175400Rows03360_03392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows03392_03424 : List CellEndpoint := [
  ⟨3977723,4231842⟩,
  ⟨3977583,4231710⟩,
  ⟨3977443,4231577⟩,
  ⟨3977303,4231445⟩,
  ⟨3977163,4231312⟩,
  ⟨3977023,4231180⟩,
  ⟨3976883,4231047⟩,
  ⟨3976743,4230915⟩,
  ⟨3976603,4230783⟩,
  ⟨3976463,4230651⟩,
  ⟨3976323,4230518⟩,
  ⟨3976183,4230386⟩,
  ⟨3976043,4230254⟩,
  ⟨3975904,4230122⟩,
  ⟨3975764,4229990⟩,
  ⟨3975624,4229858⟩,
  ⟨3975485,4229725⟩,
  ⟨3975345,4229593⟩,
  ⟨3975206,4229462⟩,
  ⟨3975066,4229330⟩,
  ⟨3974927,4229198⟩,
  ⟨3974787,4229066⟩,
  ⟨3974648,4228934⟩,
  ⟨3974508,4228802⟩,
  ⟨3974369,4228670⟩,
  ⟨3974230,4228539⟩,
  ⟨3974090,4228407⟩,
  ⟨3973951,4228275⟩,
  ⟨3973812,4228144⟩,
  ⟨3973673,4228012⟩,
  ⟨3973534,4227881⟩,
  ⟨3973395,4227749⟩
]

theorem screenA175400Block03392_03424 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03392 screenA175400Boundary03424 screenA175400Rows03392_03424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 3392 screenA175400Rows03392_03424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows03424_03456 : List CellEndpoint := [
  ⟨3973256,4227618⟩,
  ⟨3973116,4227486⟩,
  ⟨3972978,4227355⟩,
  ⟨3972839,4227223⟩,
  ⟨3972700,4227092⟩,
  ⟨3972561,4226961⟩,
  ⟨3972422,4226829⟩,
  ⟨3972283,4226698⟩,
  ⟨3972144,4226567⟩,
  ⟨3972006,4226436⟩,
  ⟨3971867,4226305⟩,
  ⟨3971728,4226174⟩,
  ⟨3971590,4226042⟩,
  ⟨3971451,4225911⟩,
  ⟨3971313,4225780⟩,
  ⟨3971174,4225649⟩,
  ⟨3971036,4225519⟩,
  ⟨3970897,4225388⟩,
  ⟨3970759,4225257⟩,
  ⟨3970620,4225126⟩,
  ⟨3970482,4224995⟩,
  ⟨3970344,4224864⟩,
  ⟨3970205,4224734⟩,
  ⟨3970067,4224603⟩,
  ⟨3969929,4224472⟩,
  ⟨3969791,4224342⟩,
  ⟨3969653,4224211⟩,
  ⟨3969515,4224081⟩,
  ⟨3969377,4223950⟩,
  ⟨3969239,4223820⟩,
  ⟨3969101,4223689⟩,
  ⟨3968963,4223559⟩
]

theorem screenA175400Block03424_03456 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03424 screenA175400Boundary03456 screenA175400Rows03424_03456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 3424 screenA175400Rows03424_03456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows03456_03488 : List CellEndpoint := [
  ⟨3968825,4223428⟩,
  ⟨3968687,4223298⟩,
  ⟨3968549,4223168⟩,
  ⟨3968411,4223037⟩,
  ⟨3968274,4222907⟩,
  ⟨3968136,4222777⟩,
  ⟨3967998,4222647⟩,
  ⟨3967860,4222517⟩,
  ⟨3967723,4222386⟩,
  ⟨3967585,4222256⟩,
  ⟨3967448,4222126⟩,
  ⟨3967310,4221996⟩,
  ⟨3967173,4221866⟩,
  ⟨3967035,4221736⟩,
  ⟨3966898,4221606⟩,
  ⟨3966760,4221477⟩,
  ⟨3966623,4221347⟩,
  ⟨3966486,4221217⟩,
  ⟨3966349,4221087⟩,
  ⟨3966211,4220957⟩,
  ⟨3966074,4220828⟩,
  ⟨3965937,4220698⟩,
  ⟨3965800,4220568⟩,
  ⟨3965663,4220439⟩,
  ⟨3965526,4220309⟩,
  ⟨3965389,4220180⟩,
  ⟨3965252,4220050⟩,
  ⟨3965115,4219921⟩,
  ⟨3964978,4219791⟩,
  ⟨3964841,4219662⟩,
  ⟨3964704,4219533⟩,
  ⟨3964567,4219403⟩
]

theorem screenA175400Block03456_03488 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03456 screenA175400Boundary03488 screenA175400Rows03456_03488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 3456 screenA175400Rows03456_03488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows03488_03520 : List CellEndpoint := [
  ⟨3964430,4219274⟩,
  ⟨3964294,4219145⟩,
  ⟨3964157,4219015⟩,
  ⟨3964020,4218886⟩,
  ⟨3963884,4218757⟩,
  ⟨3963747,4218628⟩,
  ⟨3963611,4218499⟩,
  ⟨3963474,4218370⟩,
  ⟨3963338,4218241⟩,
  ⟨3963201,4218112⟩,
  ⟨3963065,4217983⟩,
  ⟨3962928,4217854⟩,
  ⟨3962792,4217725⟩,
  ⟨3962656,4217596⟩,
  ⟨3962519,4217467⟩,
  ⟨3962383,4217338⟩,
  ⟨3962247,4217210⟩,
  ⟨3962111,4217081⟩,
  ⟨3961974,4216952⟩,
  ⟨3961838,4216823⟩,
  ⟨3961702,4216695⟩,
  ⟨3961566,4216566⟩,
  ⟨3961430,4216438⟩,
  ⟨3961294,4216309⟩,
  ⟨3961158,4216181⟩,
  ⟨3961022,4216052⟩,
  ⟨3960886,4215924⟩,
  ⟨3960751,4215795⟩,
  ⟨3960615,4215667⟩,
  ⟨3960479,4215539⟩,
  ⟨3960343,4215410⟩,
  ⟨3960208,4215282⟩
]

theorem screenA175400Block03488_03520 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03488 screenA175400Boundary03520 screenA175400Rows03488_03520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 3488 screenA175400Rows03488_03520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows03520_03552 : List CellEndpoint := [
  ⟨3960072,4215154⟩,
  ⟨3959936,4215026⟩,
  ⟨3959801,4214897⟩,
  ⟨3959665,4214769⟩,
  ⟨3959530,4214641⟩,
  ⟨3959394,4214513⟩,
  ⟨3959259,4214385⟩,
  ⟨3959123,4214257⟩,
  ⟨3958988,4214129⟩,
  ⟨3958852,4214001⟩,
  ⟨3958717,4213873⟩,
  ⟨3958582,4213745⟩,
  ⟨3958447,4213617⟩,
  ⟨3958311,4213490⟩,
  ⟨3958176,4213362⟩,
  ⟨3958041,4213234⟩,
  ⟨3957906,4213106⟩,
  ⟨3957771,4212979⟩,
  ⟨3957636,4212851⟩,
  ⟨3957501,4212723⟩,
  ⟨3957366,4212596⟩,
  ⟨3957231,4212468⟩,
  ⟨3957096,4212341⟩,
  ⟨3956961,4212213⟩,
  ⟨3956826,4212086⟩,
  ⟨3956691,4211958⟩,
  ⟨3956557,4211831⟩,
  ⟨3956422,4211704⟩,
  ⟨3956287,4211576⟩,
  ⟨3956152,4211449⟩,
  ⟨3956018,4211322⟩,
  ⟨3955883,4211194⟩
]

theorem screenA175400Block03520_03552 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03520 screenA175400Boundary03552 screenA175400Rows03520_03552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 3520 screenA175400Rows03520_03552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows03552_03584 : List CellEndpoint := [
  ⟨3955749,4211067⟩,
  ⟨3955614,4210940⟩,
  ⟨3955480,4210813⟩,
  ⟨3955345,4210686⟩,
  ⟨3955211,4210559⟩,
  ⟨3955076,4210432⟩,
  ⟨3954942,4210305⟩,
  ⟨3954807,4210178⟩,
  ⟨3954673,4210051⟩,
  ⟨3954539,4209924⟩,
  ⟨3954405,4209797⟩,
  ⟨3954270,4209670⟩,
  ⟨3954136,4209543⟩,
  ⟨3954002,4209417⟩,
  ⟨3953868,4209290⟩,
  ⟨3953734,4209163⟩,
  ⟨3953600,4209036⟩,
  ⟨3953466,4208910⟩,
  ⟨3953332,4208783⟩,
  ⟨3953198,4208657⟩,
  ⟨3953064,4208530⟩,
  ⟨3952930,4208404⟩,
  ⟨3952796,4208277⟩,
  ⟨3952663,4208151⟩,
  ⟨3952529,4208024⟩,
  ⟨3952395,4207898⟩,
  ⟨3952261,4207771⟩,
  ⟨3952128,4207645⟩,
  ⟨3951994,4207519⟩,
  ⟨3951860,4207392⟩,
  ⟨3951727,4207266⟩,
  ⟨3951593,4207140⟩
]

theorem screenA175400Block03552_03584 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03552 screenA175400Boundary03584 screenA175400Rows03552_03584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 3552 screenA175400Rows03552_03584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows03072_03136 : List CellEndpoint := screenA175400Rows03072_03104++screenA175400Rows03104_03136
theorem screenA175400Block03072_03136 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03072 screenA175400Boundary03136 screenA175400Rows03072_03136 :=
  screenA175400Block03072_03104.append screenA175400Block03104_03136

def screenA175400Rows03136_03200 : List CellEndpoint := screenA175400Rows03136_03168++screenA175400Rows03168_03200
theorem screenA175400Block03136_03200 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03136 screenA175400Boundary03200 screenA175400Rows03136_03200 :=
  screenA175400Block03136_03168.append screenA175400Block03168_03200

def screenA175400Rows03072_03200 : List CellEndpoint := screenA175400Rows03072_03136++screenA175400Rows03136_03200
theorem screenA175400Block03072_03200 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03072 screenA175400Boundary03200 screenA175400Rows03072_03200 :=
  screenA175400Block03072_03136.append screenA175400Block03136_03200

def screenA175400Rows03200_03264 : List CellEndpoint := screenA175400Rows03200_03232++screenA175400Rows03232_03264
theorem screenA175400Block03200_03264 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03200 screenA175400Boundary03264 screenA175400Rows03200_03264 :=
  screenA175400Block03200_03232.append screenA175400Block03232_03264

def screenA175400Rows03264_03328 : List CellEndpoint := screenA175400Rows03264_03296++screenA175400Rows03296_03328
theorem screenA175400Block03264_03328 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03264 screenA175400Boundary03328 screenA175400Rows03264_03328 :=
  screenA175400Block03264_03296.append screenA175400Block03296_03328

def screenA175400Rows03200_03328 : List CellEndpoint := screenA175400Rows03200_03264++screenA175400Rows03264_03328
theorem screenA175400Block03200_03328 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03200 screenA175400Boundary03328 screenA175400Rows03200_03328 :=
  screenA175400Block03200_03264.append screenA175400Block03264_03328

def screenA175400Rows03072_03328 : List CellEndpoint := screenA175400Rows03072_03200++screenA175400Rows03200_03328
theorem screenA175400Block03072_03328 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03072 screenA175400Boundary03328 screenA175400Rows03072_03328 :=
  screenA175400Block03072_03200.append screenA175400Block03200_03328

def screenA175400Rows03328_03392 : List CellEndpoint := screenA175400Rows03328_03360++screenA175400Rows03360_03392
theorem screenA175400Block03328_03392 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03328 screenA175400Boundary03392 screenA175400Rows03328_03392 :=
  screenA175400Block03328_03360.append screenA175400Block03360_03392

def screenA175400Rows03392_03456 : List CellEndpoint := screenA175400Rows03392_03424++screenA175400Rows03424_03456
theorem screenA175400Block03392_03456 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03392 screenA175400Boundary03456 screenA175400Rows03392_03456 :=
  screenA175400Block03392_03424.append screenA175400Block03424_03456

def screenA175400Rows03328_03456 : List CellEndpoint := screenA175400Rows03328_03392++screenA175400Rows03392_03456
theorem screenA175400Block03328_03456 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03328 screenA175400Boundary03456 screenA175400Rows03328_03456 :=
  screenA175400Block03328_03392.append screenA175400Block03392_03456

def screenA175400Rows03456_03520 : List CellEndpoint := screenA175400Rows03456_03488++screenA175400Rows03488_03520
theorem screenA175400Block03456_03520 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03456 screenA175400Boundary03520 screenA175400Rows03456_03520 :=
  screenA175400Block03456_03488.append screenA175400Block03488_03520

def screenA175400Rows03520_03584 : List CellEndpoint := screenA175400Rows03520_03552++screenA175400Rows03552_03584
theorem screenA175400Block03520_03584 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03520 screenA175400Boundary03584 screenA175400Rows03520_03584 :=
  screenA175400Block03520_03552.append screenA175400Block03552_03584

def screenA175400Rows03456_03584 : List CellEndpoint := screenA175400Rows03456_03520++screenA175400Rows03520_03584
theorem screenA175400Block03456_03584 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03456 screenA175400Boundary03584 screenA175400Rows03456_03584 :=
  screenA175400Block03456_03520.append screenA175400Block03520_03584

def screenA175400Rows03328_03584 : List CellEndpoint := screenA175400Rows03328_03456++screenA175400Rows03456_03584
theorem screenA175400Block03328_03584 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03328 screenA175400Boundary03584 screenA175400Rows03328_03584 :=
  screenA175400Block03328_03456.append screenA175400Block03456_03584

def screenA175400Rows03072_03584 : List CellEndpoint := screenA175400Rows03072_03328++screenA175400Rows03328_03584
theorem screenA175400Block03072_03584 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03072 screenA175400Boundary03584 screenA175400Rows03072_03584 :=
  screenA175400Block03072_03328.append screenA175400Block03328_03584

end V8.RealModel.ScreenGrid
