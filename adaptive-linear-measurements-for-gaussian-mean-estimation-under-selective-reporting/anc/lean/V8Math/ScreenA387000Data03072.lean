import V8Math.ScreenA387000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA387000Rows03072_03104 : List CellEndpoint := [
  ⟨4217797,4459428⟩,
  ⟨4217650,4459289⟩,
  ⟨4217503,4459149⟩,
  ⟨4217357,4459010⟩,
  ⟨4217210,4458870⟩,
  ⟨4217063,4458731⟩,
  ⟨4216917,4458592⟩,
  ⟨4216770,4458452⟩,
  ⟨4216624,4458313⟩,
  ⟨4216478,4458174⟩,
  ⟨4216331,4458035⟩,
  ⟨4216185,4457896⟩,
  ⟨4216038,4457757⟩,
  ⟨4215892,4457618⟩,
  ⟨4215746,4457479⟩,
  ⟨4215600,4457340⟩,
  ⟨4215454,4457201⟩,
  ⟨4215308,4457062⟩,
  ⟨4215162,4456923⟩,
  ⟨4215016,4456784⟩,
  ⟨4214870,4456645⟩,
  ⟨4214724,4456507⟩,
  ⟨4214578,4456368⟩,
  ⟨4214432,4456229⟩,
  ⟨4214286,4456091⟩,
  ⟨4214140,4455952⟩,
  ⟨4213995,4455814⟩,
  ⟨4213849,4455675⟩,
  ⟨4213703,4455537⟩,
  ⟨4213558,4455399⟩,
  ⟨4213412,4455260⟩,
  ⟨4213267,4455122⟩
]

theorem screenA387000Block03072_03104 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03072 screenA387000Boundary03104 screenA387000Rows03072_03104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 3072 screenA387000Rows03072_03104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows03104_03136 : List CellEndpoint := [
  ⟨4213121,4454984⟩,
  ⟨4212976,4454845⟩,
  ⟨4212831,4454707⟩,
  ⟨4212685,4454569⟩,
  ⟨4212540,4454431⟩,
  ⟨4212395,4454293⟩,
  ⟨4212250,4454155⟩,
  ⟨4212104,4454017⟩,
  ⟨4211959,4453879⟩,
  ⟨4211814,4453741⟩,
  ⟨4211669,4453603⟩,
  ⟨4211524,4453466⟩,
  ⟨4211379,4453328⟩,
  ⟨4211234,4453190⟩,
  ⟨4211090,4453052⟩,
  ⟨4210945,4452915⟩,
  ⟨4210800,4452777⟩,
  ⟨4210655,4452640⟩,
  ⟨4210511,4452502⟩,
  ⟨4210366,4452365⟩,
  ⟨4210221,4452227⟩,
  ⟨4210077,4452090⟩,
  ⟨4209932,4451952⟩,
  ⟨4209788,4451815⟩,
  ⟨4209643,4451678⟩,
  ⟨4209499,4451540⟩,
  ⟨4209355,4451403⟩,
  ⟨4209210,4451266⟩,
  ⟨4209066,4451129⟩,
  ⟨4208922,4450992⟩,
  ⟨4208778,4450855⟩,
  ⟨4208633,4450718⟩
]

theorem screenA387000Block03104_03136 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03104 screenA387000Boundary03136 screenA387000Rows03104_03136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 3104 screenA387000Rows03104_03136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows03136_03168 : List CellEndpoint := [
  ⟨4208489,4450581⟩,
  ⟨4208345,4450444⟩,
  ⟨4208201,4450307⟩,
  ⟨4208057,4450170⟩,
  ⟨4207913,4450033⟩,
  ⟨4207769,4449897⟩,
  ⟨4207625,4449760⟩,
  ⟨4207482,4449623⟩,
  ⟨4207338,4449486⟩,
  ⟨4207194,4449350⟩,
  ⟨4207050,4449213⟩,
  ⟨4206907,4449077⟩,
  ⟨4206763,4448940⟩,
  ⟨4206620,4448804⟩,
  ⟨4206476,4448667⟩,
  ⟨4206333,4448531⟩,
  ⟨4206189,4448395⟩,
  ⟨4206046,4448258⟩,
  ⟨4205902,4448122⟩,
  ⟨4205759,4447986⟩,
  ⟨4205616,4447850⟩,
  ⟨4205473,4447714⟩,
  ⟨4205329,4447577⟩,
  ⟨4205186,4447441⟩,
  ⟨4205043,4447305⟩,
  ⟨4204900,4447169⟩,
  ⟨4204757,4447033⟩,
  ⟨4204614,4446898⟩,
  ⟨4204471,4446762⟩,
  ⟨4204328,4446626⟩,
  ⟨4204185,4446490⟩,
  ⟨4204042,4446354⟩
]

theorem screenA387000Block03136_03168 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03136 screenA387000Boundary03168 screenA387000Rows03136_03168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 3136 screenA387000Rows03136_03168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows03168_03200 : List CellEndpoint := [
  ⟨4203900,4446219⟩,
  ⟨4203757,4446083⟩,
  ⟨4203614,4445947⟩,
  ⟨4203471,4445812⟩,
  ⟨4203329,4445676⟩,
  ⟨4203186,4445541⟩,
  ⟨4203044,4445405⟩,
  ⟨4202901,4445270⟩,
  ⟨4202759,4445134⟩,
  ⟨4202616,4444999⟩,
  ⟨4202474,4444864⟩,
  ⟨4202331,4444728⟩,
  ⟨4202189,4444593⟩,
  ⟨4202047,4444458⟩,
  ⟨4201905,4444323⟩,
  ⟨4201762,4444188⟩,
  ⟨4201620,4444053⟩,
  ⟨4201478,4443918⟩,
  ⟨4201336,4443783⟩,
  ⟨4201194,4443648⟩,
  ⟨4201052,4443513⟩,
  ⟨4200910,4443378⟩,
  ⟨4200768,4443243⟩,
  ⟨4200626,4443108⟩,
  ⟨4200485,4442973⟩,
  ⟨4200343,4442839⟩,
  ⟨4200201,4442704⟩,
  ⟨4200059,4442569⟩,
  ⟨4199918,4442435⟩,
  ⟨4199776,4442300⟩,
  ⟨4199634,4442165⟩,
  ⟨4199493,4442031⟩
]

theorem screenA387000Block03168_03200 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03168 screenA387000Boundary03200 screenA387000Rows03168_03200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 3168 screenA387000Rows03168_03200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows03200_03232 : List CellEndpoint := [
  ⟨4199351,4441896⟩,
  ⟨4199210,4441762⟩,
  ⟨4199068,4441628⟩,
  ⟨4198927,4441493⟩,
  ⟨4198786,4441359⟩,
  ⟨4198644,4441225⟩,
  ⟨4198503,4441090⟩,
  ⟨4198362,4440956⟩,
  ⟨4198221,4440822⟩,
  ⟨4198080,4440688⟩,
  ⟨4197939,4440554⟩,
  ⟨4197797,4440420⟩,
  ⟨4197656,4440286⟩,
  ⟨4197515,4440152⟩,
  ⟨4197374,4440018⟩,
  ⟨4197234,4439884⟩,
  ⟨4197093,4439750⟩,
  ⟨4196952,4439616⟩,
  ⟨4196811,4439482⟩,
  ⟨4196670,4439349⟩,
  ⟨4196530,4439215⟩,
  ⟨4196389,4439081⟩,
  ⟨4196248,4438948⟩,
  ⟨4196108,4438814⟩,
  ⟨4195967,4438681⟩,
  ⟨4195827,4438547⟩,
  ⟨4195686,4438414⟩,
  ⟨4195546,4438280⟩,
  ⟨4195405,4438147⟩,
  ⟨4195265,4438013⟩,
  ⟨4195125,4437880⟩,
  ⟨4194984,4437747⟩
]

theorem screenA387000Block03200_03232 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03200 screenA387000Boundary03232 screenA387000Rows03200_03232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 3200 screenA387000Rows03200_03232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows03232_03264 : List CellEndpoint := [
  ⟨4194844,4437613⟩,
  ⟨4194704,4437480⟩,
  ⟨4194564,4437347⟩,
  ⟨4194424,4437214⟩,
  ⟨4194283,4437081⟩,
  ⟨4194143,4436948⟩,
  ⟨4194003,4436815⟩,
  ⟨4193863,4436682⟩,
  ⟨4193724,4436549⟩,
  ⟨4193584,4436416⟩,
  ⟨4193444,4436283⟩,
  ⟨4193304,4436150⟩,
  ⟨4193164,4436017⟩,
  ⟨4193024,4435884⟩,
  ⟨4192885,4435752⟩,
  ⟨4192745,4435619⟩,
  ⟨4192605,4435486⟩,
  ⟨4192466,4435354⟩,
  ⟨4192326,4435221⟩,
  ⟨4192187,4435089⟩,
  ⟨4192047,4434956⟩,
  ⟨4191908,4434824⟩,
  ⟨4191769,4434691⟩,
  ⟨4191629,4434559⟩,
  ⟨4191490,4434426⟩,
  ⟨4191351,4434294⟩,
  ⟨4191211,4434162⟩,
  ⟨4191072,4434030⟩,
  ⟨4190933,4433897⟩,
  ⟨4190794,4433765⟩,
  ⟨4190655,4433633⟩,
  ⟨4190516,4433501⟩
]

theorem screenA387000Block03232_03264 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03232 screenA387000Boundary03264 screenA387000Rows03232_03264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 3232 screenA387000Rows03232_03264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows03264_03296 : List CellEndpoint := [
  ⟨4190377,4433369⟩,
  ⟨4190238,4433237⟩,
  ⟨4190099,4433105⟩,
  ⟨4189960,4432973⟩,
  ⟨4189821,4432841⟩,
  ⟨4189682,4432709⟩,
  ⟨4189544,4432577⟩,
  ⟨4189405,4432445⟩,
  ⟨4189266,4432314⟩,
  ⟨4189128,4432182⟩,
  ⟨4188989,4432050⟩,
  ⟨4188850,4431919⟩,
  ⟨4188712,4431787⟩,
  ⟨4188573,4431655⟩,
  ⟨4188435,4431524⟩,
  ⟨4188296,4431392⟩,
  ⟨4188158,4431261⟩,
  ⟨4188020,4431129⟩,
  ⟨4187881,4430998⟩,
  ⟨4187743,4430867⟩,
  ⟨4187605,4430735⟩,
  ⟨4187467,4430604⟩,
  ⟨4187328,4430473⟩,
  ⟨4187190,4430341⟩,
  ⟨4187052,4430210⟩,
  ⟨4186914,4430079⟩,
  ⟨4186776,4429948⟩,
  ⟨4186638,4429817⟩,
  ⟨4186500,4429686⟩,
  ⟨4186362,4429555⟩,
  ⟨4186224,4429424⟩,
  ⟨4186087,4429293⟩
]

theorem screenA387000Block03264_03296 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03264 screenA387000Boundary03296 screenA387000Rows03264_03296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 3264 screenA387000Rows03264_03296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows03296_03328 : List CellEndpoint := [
  ⟨4185949,4429162⟩,
  ⟨4185811,4429031⟩,
  ⟨4185673,4428900⟩,
  ⟨4185536,4428770⟩,
  ⟨4185398,4428639⟩,
  ⟨4185260,4428508⟩,
  ⟨4185123,4428377⟩,
  ⟨4184985,4428247⟩,
  ⟨4184848,4428116⟩,
  ⟨4184710,4427986⟩,
  ⟨4184573,4427855⟩,
  ⟨4184436,4427725⟩,
  ⟨4184298,4427594⟩,
  ⟨4184161,4427464⟩,
  ⟨4184024,4427333⟩,
  ⟨4183887,4427203⟩,
  ⟨4183749,4427073⟩,
  ⟨4183612,4426942⟩,
  ⟨4183475,4426812⟩,
  ⟨4183338,4426682⟩,
  ⟨4183201,4426552⟩,
  ⟨4183064,4426422⟩,
  ⟨4182927,4426291⟩,
  ⟨4182790,4426161⟩,
  ⟨4182653,4426031⟩,
  ⟨4182516,4425901⟩,
  ⟨4182380,4425771⟩,
  ⟨4182243,4425641⟩,
  ⟨4182106,4425512⟩,
  ⟨4181969,4425382⟩,
  ⟨4181833,4425252⟩,
  ⟨4181696,4425122⟩
]

theorem screenA387000Block03296_03328 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03296 screenA387000Boundary03328 screenA387000Rows03296_03328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 3296 screenA387000Rows03296_03328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows03328_03360 : List CellEndpoint := [
  ⟨4181559,4424992⟩,
  ⟨4181423,4424863⟩,
  ⟨4181286,4424733⟩,
  ⟨4181150,4424603⟩,
  ⟨4181013,4424474⟩,
  ⟨4180877,4424344⟩,
  ⟨4180741,4424215⟩,
  ⟨4180604,4424085⟩,
  ⟨4180468,4423956⟩,
  ⟨4180332,4423826⟩,
  ⟨4180196,4423697⟩,
  ⟨4180059,4423567⟩,
  ⟨4179923,4423438⟩,
  ⟨4179787,4423309⟩,
  ⟨4179651,4423180⟩,
  ⟨4179515,4423050⟩,
  ⟨4179379,4422921⟩,
  ⟨4179243,4422792⟩,
  ⟨4179107,4422663⟩,
  ⟨4178971,4422534⟩,
  ⟨4178835,4422405⟩,
  ⟨4178700,4422276⟩,
  ⟨4178564,4422147⟩,
  ⟨4178428,4422018⟩,
  ⟨4178292,4421889⟩,
  ⟨4178157,4421760⟩,
  ⟨4178021,4421631⟩,
  ⟨4177885,4421502⟩,
  ⟨4177750,4421374⟩,
  ⟨4177614,4421245⟩,
  ⟨4177479,4421116⟩,
  ⟨4177343,4420988⟩
]

theorem screenA387000Block03328_03360 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03328 screenA387000Boundary03360 screenA387000Rows03328_03360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 3328 screenA387000Rows03328_03360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows03360_03392 : List CellEndpoint := [
  ⟨4177208,4420859⟩,
  ⟨4177073,4420730⟩,
  ⟨4176937,4420602⟩,
  ⟨4176802,4420473⟩,
  ⟨4176667,4420345⟩,
  ⟨4176531,4420216⟩,
  ⟨4176396,4420088⟩,
  ⟨4176261,4419959⟩,
  ⟨4176126,4419831⟩,
  ⟨4175991,4419703⟩,
  ⟨4175856,4419575⟩,
  ⟨4175721,4419446⟩,
  ⟨4175586,4419318⟩,
  ⟨4175451,4419190⟩,
  ⟨4175316,4419062⟩,
  ⟨4175181,4418934⟩,
  ⟨4175046,4418806⟩,
  ⟨4174911,4418678⟩,
  ⟨4174777,4418550⟩,
  ⟨4174642,4418422⟩,
  ⟨4174507,4418294⟩,
  ⟨4174372,4418166⟩,
  ⟨4174238,4418038⟩,
  ⟨4174103,4417910⟩,
  ⟨4173969,4417782⟩,
  ⟨4173834,4417655⟩,
  ⟨4173700,4417527⟩,
  ⟨4173565,4417399⟩,
  ⟨4173431,4417271⟩,
  ⟨4173296,4417144⟩,
  ⟨4173162,4417016⟩,
  ⟨4173028,4416889⟩
]

theorem screenA387000Block03360_03392 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03360 screenA387000Boundary03392 screenA387000Rows03360_03392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 3360 screenA387000Rows03360_03392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows03392_03424 : List CellEndpoint := [
  ⟨4172894,4416761⟩,
  ⟨4172759,4416634⟩,
  ⟨4172625,4416506⟩,
  ⟨4172491,4416379⟩,
  ⟨4172357,4416251⟩,
  ⟨4172223,4416124⟩,
  ⟨4172089,4415997⟩,
  ⟨4171955,4415869⟩,
  ⟨4171821,4415742⟩,
  ⟨4171687,4415615⟩,
  ⟨4171553,4415488⟩,
  ⟨4171419,4415361⟩,
  ⟨4171285,4415234⟩,
  ⟨4171151,4415106⟩,
  ⟨4171018,4414979⟩,
  ⟨4170884,4414852⟩,
  ⟨4170750,4414725⟩,
  ⟨4170616,4414599⟩,
  ⟨4170483,4414472⟩,
  ⟨4170349,4414345⟩,
  ⟨4170216,4414218⟩,
  ⟨4170082,4414091⟩,
  ⟨4169949,4413964⟩,
  ⟨4169815,4413838⟩,
  ⟨4169682,4413711⟩,
  ⟨4169548,4413584⟩,
  ⟨4169415,4413458⟩,
  ⟨4169282,4413331⟩,
  ⟨4169148,4413204⟩,
  ⟨4169015,4413078⟩,
  ⟨4168882,4412951⟩,
  ⟨4168749,4412825⟩
]

theorem screenA387000Block03392_03424 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03392 screenA387000Boundary03424 screenA387000Rows03392_03424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 3392 screenA387000Rows03392_03424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows03424_03456 : List CellEndpoint := [
  ⟨4168616,4412698⟩,
  ⟨4168483,4412572⟩,
  ⟨4168350,4412446⟩,
  ⟨4168216,4412319⟩,
  ⟨4168083,4412193⟩,
  ⟨4167951,4412067⟩,
  ⟨4167818,4411941⟩,
  ⟨4167685,4411814⟩,
  ⟨4167552,4411688⟩,
  ⟨4167419,4411562⟩,
  ⟨4167286,4411436⟩,
  ⟨4167153,4411310⟩,
  ⟨4167021,4411184⟩,
  ⟨4166888,4411058⟩,
  ⟨4166755,4410932⟩,
  ⟨4166623,4410806⟩,
  ⟨4166490,4410680⟩,
  ⟨4166358,4410554⟩,
  ⟨4166225,4410428⟩,
  ⟨4166093,4410303⟩,
  ⟨4165960,4410177⟩,
  ⟨4165828,4410051⟩,
  ⟨4165695,4409925⟩,
  ⟨4165563,4409800⟩,
  ⟨4165431,4409674⟩,
  ⟨4165299,4409548⟩,
  ⟨4165166,4409423⟩,
  ⟨4165034,4409297⟩,
  ⟨4164902,4409172⟩,
  ⟨4164770,4409046⟩,
  ⟨4164638,4408921⟩,
  ⟨4164506,4408796⟩
]

theorem screenA387000Block03424_03456 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03424 screenA387000Boundary03456 screenA387000Rows03424_03456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 3424 screenA387000Rows03424_03456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows03456_03488 : List CellEndpoint := [
  ⟨4164374,4408670⟩,
  ⟨4164242,4408545⟩,
  ⟨4164110,4408420⟩,
  ⟨4163978,4408294⟩,
  ⟨4163846,4408169⟩,
  ⟨4163714,4408044⟩,
  ⟨4163582,4407919⟩,
  ⟨4163450,4407793⟩,
  ⟨4163319,4407668⟩,
  ⟨4163187,4407543⟩,
  ⟨4163055,4407418⟩,
  ⟨4162924,4407293⟩,
  ⟨4162792,4407168⟩,
  ⟨4162660,4407043⟩,
  ⟨4162529,4406918⟩,
  ⟨4162397,4406794⟩,
  ⟨4162266,4406669⟩,
  ⟨4162134,4406544⟩,
  ⟨4162003,4406419⟩,
  ⟨4161872,4406294⟩,
  ⟨4161740,4406170⟩,
  ⟨4161609,4406045⟩,
  ⟨4161478,4405920⟩,
  ⟨4161346,4405796⟩,
  ⟨4161215,4405671⟩,
  ⟨4161084,4405547⟩,
  ⟨4160953,4405422⟩,
  ⟨4160822,4405298⟩,
  ⟨4160691,4405173⟩,
  ⟨4160560,4405049⟩,
  ⟨4160429,4404924⟩,
  ⟨4160298,4404800⟩
]

theorem screenA387000Block03456_03488 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03456 screenA387000Boundary03488 screenA387000Rows03456_03488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 3456 screenA387000Rows03456_03488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows03488_03520 : List CellEndpoint := [
  ⟨4160167,4404676⟩,
  ⟨4160036,4404551⟩,
  ⟨4159905,4404427⟩,
  ⟨4159774,4404303⟩,
  ⟨4159643,4404179⟩,
  ⟨4159513,4404055⟩,
  ⟨4159382,4403930⟩,
  ⟨4159251,4403806⟩,
  ⟨4159121,4403682⟩,
  ⟨4158990,4403558⟩,
  ⟨4158859,4403434⟩,
  ⟨4158729,4403310⟩,
  ⟨4158598,4403186⟩,
  ⟨4158468,4403062⟩,
  ⟨4158337,4402939⟩,
  ⟨4158207,4402815⟩,
  ⟨4158076,4402691⟩,
  ⟨4157946,4402567⟩,
  ⟨4157816,4402443⟩,
  ⟨4157685,4402320⟩,
  ⟨4157555,4402196⟩,
  ⟨4157425,4402072⟩,
  ⟨4157295,4401949⟩,
  ⟨4157165,4401825⟩,
  ⟨4157034,4401702⟩,
  ⟨4156904,4401578⟩,
  ⟨4156774,4401455⟩,
  ⟨4156644,4401331⟩,
  ⟨4156514,4401208⟩,
  ⟨4156384,4401084⟩,
  ⟨4156254,4400961⟩,
  ⟨4156124,4400838⟩
]

theorem screenA387000Block03488_03520 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03488 screenA387000Boundary03520 screenA387000Rows03488_03520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 3488 screenA387000Rows03488_03520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows03520_03552 : List CellEndpoint := [
  ⟨4155995,4400714⟩,
  ⟨4155865,4400591⟩,
  ⟨4155735,4400468⟩,
  ⟨4155605,4400345⟩,
  ⟨4155475,4400221⟩,
  ⟨4155346,4400098⟩,
  ⟨4155216,4399975⟩,
  ⟨4155086,4399852⟩,
  ⟨4154957,4399729⟩,
  ⟨4154827,4399606⟩,
  ⟨4154698,4399483⟩,
  ⟨4154568,4399360⟩,
  ⟨4154439,4399237⟩,
  ⟨4154309,4399114⟩,
  ⟨4154180,4398992⟩,
  ⟨4154051,4398869⟩,
  ⟨4153921,4398746⟩,
  ⟨4153792,4398623⟩,
  ⟨4153663,4398500⟩,
  ⟨4153533,4398378⟩,
  ⟨4153404,4398255⟩,
  ⟨4153275,4398133⟩,
  ⟨4153146,4398010⟩,
  ⟨4153017,4397887⟩,
  ⟨4152888,4397765⟩,
  ⟨4152759,4397642⟩,
  ⟨4152630,4397520⟩,
  ⟨4152501,4397397⟩,
  ⟨4152372,4397275⟩,
  ⟨4152243,4397153⟩,
  ⟨4152114,4397030⟩,
  ⟨4151985,4396908⟩
]

theorem screenA387000Block03520_03552 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03520 screenA387000Boundary03552 screenA387000Rows03520_03552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 3520 screenA387000Rows03520_03552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows03552_03584 : List CellEndpoint := [
  ⟨4151856,4396786⟩,
  ⟨4151728,4396663⟩,
  ⟨4151599,4396541⟩,
  ⟨4151470,4396419⟩,
  ⟨4151341,4396297⟩,
  ⟨4151213,4396175⟩,
  ⟨4151084,4396053⟩,
  ⟨4150956,4395931⟩,
  ⟨4150827,4395809⟩,
  ⟨4150699,4395687⟩,
  ⟨4150570,4395565⟩,
  ⟨4150442,4395443⟩,
  ⟨4150313,4395321⟩,
  ⟨4150185,4395199⟩,
  ⟨4150056,4395077⟩,
  ⟨4149928,4394955⟩,
  ⟨4149800,4394833⟩,
  ⟨4149672,4394712⟩,
  ⟨4149543,4394590⟩,
  ⟨4149415,4394468⟩,
  ⟨4149287,4394347⟩,
  ⟨4149159,4394225⟩,
  ⟨4149031,4394103⟩,
  ⟨4148903,4393982⟩,
  ⟨4148775,4393860⟩,
  ⟨4148647,4393739⟩,
  ⟨4148519,4393617⟩,
  ⟨4148391,4393496⟩,
  ⟨4148263,4393374⟩,
  ⟨4148135,4393253⟩,
  ⟨4148007,4393132⟩,
  ⟨4147879,4393010⟩
]

theorem screenA387000Block03552_03584 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03552 screenA387000Boundary03584 screenA387000Rows03552_03584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 3552 screenA387000Rows03552_03584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows03072_03136 : List CellEndpoint := screenA387000Rows03072_03104++screenA387000Rows03104_03136
theorem screenA387000Block03072_03136 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03072 screenA387000Boundary03136 screenA387000Rows03072_03136 :=
  screenA387000Block03072_03104.append screenA387000Block03104_03136

def screenA387000Rows03136_03200 : List CellEndpoint := screenA387000Rows03136_03168++screenA387000Rows03168_03200
theorem screenA387000Block03136_03200 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03136 screenA387000Boundary03200 screenA387000Rows03136_03200 :=
  screenA387000Block03136_03168.append screenA387000Block03168_03200

def screenA387000Rows03072_03200 : List CellEndpoint := screenA387000Rows03072_03136++screenA387000Rows03136_03200
theorem screenA387000Block03072_03200 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03072 screenA387000Boundary03200 screenA387000Rows03072_03200 :=
  screenA387000Block03072_03136.append screenA387000Block03136_03200

def screenA387000Rows03200_03264 : List CellEndpoint := screenA387000Rows03200_03232++screenA387000Rows03232_03264
theorem screenA387000Block03200_03264 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03200 screenA387000Boundary03264 screenA387000Rows03200_03264 :=
  screenA387000Block03200_03232.append screenA387000Block03232_03264

def screenA387000Rows03264_03328 : List CellEndpoint := screenA387000Rows03264_03296++screenA387000Rows03296_03328
theorem screenA387000Block03264_03328 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03264 screenA387000Boundary03328 screenA387000Rows03264_03328 :=
  screenA387000Block03264_03296.append screenA387000Block03296_03328

def screenA387000Rows03200_03328 : List CellEndpoint := screenA387000Rows03200_03264++screenA387000Rows03264_03328
theorem screenA387000Block03200_03328 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03200 screenA387000Boundary03328 screenA387000Rows03200_03328 :=
  screenA387000Block03200_03264.append screenA387000Block03264_03328

def screenA387000Rows03072_03328 : List CellEndpoint := screenA387000Rows03072_03200++screenA387000Rows03200_03328
theorem screenA387000Block03072_03328 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03072 screenA387000Boundary03328 screenA387000Rows03072_03328 :=
  screenA387000Block03072_03200.append screenA387000Block03200_03328

def screenA387000Rows03328_03392 : List CellEndpoint := screenA387000Rows03328_03360++screenA387000Rows03360_03392
theorem screenA387000Block03328_03392 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03328 screenA387000Boundary03392 screenA387000Rows03328_03392 :=
  screenA387000Block03328_03360.append screenA387000Block03360_03392

def screenA387000Rows03392_03456 : List CellEndpoint := screenA387000Rows03392_03424++screenA387000Rows03424_03456
theorem screenA387000Block03392_03456 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03392 screenA387000Boundary03456 screenA387000Rows03392_03456 :=
  screenA387000Block03392_03424.append screenA387000Block03424_03456

def screenA387000Rows03328_03456 : List CellEndpoint := screenA387000Rows03328_03392++screenA387000Rows03392_03456
theorem screenA387000Block03328_03456 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03328 screenA387000Boundary03456 screenA387000Rows03328_03456 :=
  screenA387000Block03328_03392.append screenA387000Block03392_03456

def screenA387000Rows03456_03520 : List CellEndpoint := screenA387000Rows03456_03488++screenA387000Rows03488_03520
theorem screenA387000Block03456_03520 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03456 screenA387000Boundary03520 screenA387000Rows03456_03520 :=
  screenA387000Block03456_03488.append screenA387000Block03488_03520

def screenA387000Rows03520_03584 : List CellEndpoint := screenA387000Rows03520_03552++screenA387000Rows03552_03584
theorem screenA387000Block03520_03584 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03520 screenA387000Boundary03584 screenA387000Rows03520_03584 :=
  screenA387000Block03520_03552.append screenA387000Block03552_03584

def screenA387000Rows03456_03584 : List CellEndpoint := screenA387000Rows03456_03520++screenA387000Rows03520_03584
theorem screenA387000Block03456_03584 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03456 screenA387000Boundary03584 screenA387000Rows03456_03584 :=
  screenA387000Block03456_03520.append screenA387000Block03520_03584

def screenA387000Rows03328_03584 : List CellEndpoint := screenA387000Rows03328_03456++screenA387000Rows03456_03584
theorem screenA387000Block03328_03584 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03328 screenA387000Boundary03584 screenA387000Rows03328_03584 :=
  screenA387000Block03328_03456.append screenA387000Block03456_03584

def screenA387000Rows03072_03584 : List CellEndpoint := screenA387000Rows03072_03328++screenA387000Rows03328_03584
theorem screenA387000Block03072_03584 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03072 screenA387000Boundary03584 screenA387000Rows03072_03584 :=
  screenA387000Block03072_03328.append screenA387000Block03328_03584

end V8.RealModel.ScreenGrid
