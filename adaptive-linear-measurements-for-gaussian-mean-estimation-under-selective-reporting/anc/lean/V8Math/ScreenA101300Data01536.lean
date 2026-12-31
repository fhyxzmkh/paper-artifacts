import V8Math.ScreenA101300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA101300Rows01536_01568 : List CellEndpoint := [
  ⟨4210248,4452395⟩,
  ⟨4209955,4452115⟩,
  ⟨4209661,4451836⟩,
  ⟨4209367,4451557⟩,
  ⟨4209074,4451278⟩,
  ⟨4208781,4450999⟩,
  ⟨4208488,4450721⟩,
  ⟨4208195,4450442⟩,
  ⟨4207902,4450164⟩,
  ⟨4207610,4449886⟩,
  ⟨4207317,4449608⟩,
  ⟨4207025,4449330⟩,
  ⟨4206733,4449053⟩,
  ⟨4206441,4448775⟩,
  ⟨4206150,4448498⟩,
  ⟨4205858,4448221⟩,
  ⟨4205567,4447944⟩,
  ⟨4205276,4447667⟩,
  ⟨4204985,4447390⟩,
  ⟨4204694,4447114⟩,
  ⟨4204403,4446838⟩,
  ⟨4204113,4446561⟩,
  ⟨4203822,4446285⟩,
  ⟨4203532,4446010⟩,
  ⟨4203242,4445734⟩,
  ⟨4202953,4445458⟩,
  ⟨4202663,4445183⟩,
  ⟨4202373,4444908⟩,
  ⟨4202084,4444633⟩,
  ⟨4201795,4444358⟩,
  ⟨4201506,4444083⟩,
  ⟨4201217,4443809⟩
]

theorem screenA101300Block01536_01568 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01536 screenA101300Boundary01568 screenA101300Rows01536_01568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 1536 screenA101300Rows01536_01568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows01568_01600 : List CellEndpoint := [
  ⟨4200929,4443534⟩,
  ⟨4200640,4443260⟩,
  ⟨4200352,4442986⟩,
  ⟨4200064,4442712⟩,
  ⟨4199776,4442439⟩,
  ⟨4199488,4442165⟩,
  ⟨4199200,4441891⟩,
  ⟨4198913,4441618⟩,
  ⟨4198625,4441345⟩,
  ⟨4198338,4441072⟩,
  ⟨4198051,4440799⟩,
  ⟨4197764,4440527⟩,
  ⟨4197478,4440254⟩,
  ⟨4197191,4439982⟩,
  ⟨4196905,4439710⟩,
  ⟨4196619,4439438⟩,
  ⟨4196333,4439166⟩,
  ⟨4196047,4438894⟩,
  ⟨4195761,4438623⟩,
  ⟨4195476,4438351⟩,
  ⟨4195190,4438080⟩,
  ⟨4194905,4437809⟩,
  ⟨4194620,4437538⟩,
  ⟨4194335,4437267⟩,
  ⟨4194051,4436997⟩,
  ⟨4193766,4436726⟩,
  ⟨4193482,4436456⟩,
  ⟨4193197,4436186⟩,
  ⟨4192913,4435916⟩,
  ⟨4192629,4435646⟩,
  ⟨4192346,4435376⟩,
  ⟨4192062,4435107⟩
]

theorem screenA101300Block01568_01600 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01568 screenA101300Boundary01600 screenA101300Rows01568_01600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 1568 screenA101300Rows01568_01600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows01600_01632 : List CellEndpoint := [
  ⟨4191779,4434837⟩,
  ⟨4191495,4434568⟩,
  ⟨4191212,4434299⟩,
  ⟨4190929,4434030⟩,
  ⟨4190646,4433761⟩,
  ⟨4190364,4433493⟩,
  ⟨4190081,4433224⟩,
  ⟨4189799,4432956⟩,
  ⟨4189517,4432688⟩,
  ⟨4189235,4432420⟩,
  ⟨4188953,4432152⟩,
  ⟨4188671,4431884⟩,
  ⟨4188390,4431617⟩,
  ⟨4188108,4431349⟩,
  ⟨4187827,4431082⟩,
  ⟨4187546,4430815⟩,
  ⟨4187265,4430548⟩,
  ⟨4186985,4430281⟩,
  ⟨4186704,4430015⟩,
  ⟨4186424,4429748⟩,
  ⟨4186143,4429482⟩,
  ⟨4185863,4429216⟩,
  ⟨4185583,4428950⟩,
  ⟨4185303,4428684⟩,
  ⟨4185024,4428418⟩,
  ⟨4184744,4428152⟩,
  ⟨4184465,4427887⟩,
  ⟨4184186,4427622⟩,
  ⟨4183907,4427357⟩,
  ⟨4183628,4427092⟩,
  ⟨4183349,4426827⟩,
  ⟨4183070,4426562⟩
]

theorem screenA101300Block01600_01632 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01600 screenA101300Boundary01632 screenA101300Rows01600_01632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 1600 screenA101300Rows01600_01632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows01632_01664 : List CellEndpoint := [
  ⟨4182792,4426297⟩,
  ⟨4182514,4426033⟩,
  ⟨4182236,4425769⟩,
  ⟨4181958,4425505⟩,
  ⟨4181680,4425241⟩,
  ⟨4181402,4424977⟩,
  ⟨4181125,4424713⟩,
  ⟨4180847,4424450⟩,
  ⟨4180570,4424186⟩,
  ⟨4180293,4423923⟩,
  ⟨4180016,4423660⟩,
  ⟨4179740,4423397⟩,
  ⟨4179463,4423134⟩,
  ⟨4179187,4422872⟩,
  ⟨4178910,4422609⟩,
  ⟨4178634,4422347⟩,
  ⟨4178358,4422084⟩,
  ⟨4178082,4421822⟩,
  ⟨4177807,4421560⟩,
  ⟨4177531,4421299⟩,
  ⟨4177256,4421037⟩,
  ⟨4176981,4420776⟩,
  ⟨4176705,4420514⟩,
  ⟨4176431,4420253⟩,
  ⟨4176156,4419992⟩,
  ⟨4175881,4419731⟩,
  ⟨4175607,4419470⟩,
  ⟨4175332,4419210⟩,
  ⟨4175058,4418949⟩,
  ⟨4174784,4418689⟩,
  ⟨4174510,4418429⟩,
  ⟨4174236,4418168⟩
]

theorem screenA101300Block01632_01664 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01632 screenA101300Boundary01664 screenA101300Rows01632_01664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 1632 screenA101300Rows01632_01664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows01664_01696 : List CellEndpoint := [
  ⟨4173963,4417909⟩,
  ⟨4173689,4417649⟩,
  ⟨4173416,4417389⟩,
  ⟨4173143,4417130⟩,
  ⟨4172870,4416870⟩,
  ⟨4172597,4416611⟩,
  ⟨4172324,4416352⟩,
  ⟨4172052,4416093⟩,
  ⟨4171779,4415834⟩,
  ⟨4171507,4415576⟩,
  ⟨4171235,4415317⟩,
  ⟨4170963,4415059⟩,
  ⟨4170691,4414801⟩,
  ⟨4170420,4414542⟩,
  ⟨4170148,4414284⟩,
  ⟨4169877,4414027⟩,
  ⟨4169605,4413769⟩,
  ⟨4169334,4413511⟩,
  ⟨4169063,4413254⟩,
  ⟨4168793,4412997⟩,
  ⟨4168522,4412740⟩,
  ⟨4168251,4412483⟩,
  ⟨4167981,4412226⟩,
  ⟨4167711,4411969⟩,
  ⟨4167441,4411713⟩,
  ⟨4167171,4411456⟩,
  ⟨4166901,4411200⟩,
  ⟨4166631,4410944⟩,
  ⟨4166362,4410688⟩,
  ⟨4166092,4410432⟩,
  ⟨4165823,4410176⟩,
  ⟨4165554,4409921⟩
]

theorem screenA101300Block01664_01696 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01664 screenA101300Boundary01696 screenA101300Rows01664_01696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 1664 screenA101300Rows01664_01696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows01696_01728 : List CellEndpoint := [
  ⟨4165285,4409665⟩,
  ⟨4165016,4409410⟩,
  ⟨4164748,4409155⟩,
  ⟨4164479,4408900⟩,
  ⟨4164211,4408645⟩,
  ⟨4163943,4408390⟩,
  ⟨4163675,4408135⟩,
  ⟨4163407,4407881⟩,
  ⟨4163139,4407627⟩,
  ⟨4162871,4407372⟩,
  ⟨4162604,4407118⟩,
  ⟨4162336,4406864⟩,
  ⟨4162069,4406610⟩,
  ⟨4161802,4406357⟩,
  ⟨4161535,4406103⟩,
  ⟨4161268,4405850⟩,
  ⟨4161002,4405597⟩,
  ⟨4160735,4405343⟩,
  ⟨4160469,4405090⟩,
  ⟨4160202,4404838⟩,
  ⟨4159936,4404585⟩,
  ⟨4159670,4404332⟩,
  ⟨4159404,4404080⟩,
  ⟨4159139,4403827⟩,
  ⟨4158873,4403575⟩,
  ⟨4158608,4403323⟩,
  ⟨4158342,4403071⟩,
  ⟨4158077,4402819⟩,
  ⟨4157812,4402568⟩,
  ⟨4157547,4402316⟩,
  ⟨4157283,4402065⟩,
  ⟨4157018,4401813⟩
]

theorem screenA101300Block01696_01728 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01696 screenA101300Boundary01728 screenA101300Rows01696_01728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 1696 screenA101300Rows01696_01728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows01728_01760 : List CellEndpoint := [
  ⟨4156754,4401562⟩,
  ⟨4156489,4401311⟩,
  ⟨4156225,4401060⟩,
  ⟨4155961,4400810⟩,
  ⟨4155697,4400559⟩,
  ⟨4155434,4400309⟩,
  ⟨4155170,4400058⟩,
  ⟨4154906,4399808⟩,
  ⟨4154643,4399558⟩,
  ⟨4154380,4399308⟩,
  ⟨4154117,4399058⟩,
  ⟨4153854,4398808⟩,
  ⟨4153591,4398559⟩,
  ⟨4153328,4398309⟩,
  ⟨4153066,4398060⟩,
  ⟨4152803,4397811⟩,
  ⟨4152541,4397562⟩,
  ⟨4152279,4397313⟩,
  ⟨4152017,4397064⟩,
  ⟨4151755,4396816⟩,
  ⟨4151493,4396567⟩,
  ⟨4151232,4396319⟩,
  ⟨4150970,4396070⟩,
  ⟨4150709,4395822⟩,
  ⟨4150448,4395574⟩,
  ⟨4150187,4395326⟩,
  ⟨4149926,4395079⟩,
  ⟨4149665,4394831⟩,
  ⟨4149404,4394583⟩,
  ⟨4149144,4394336⟩,
  ⟨4148884,4394089⟩,
  ⟨4148623,4393842⟩
]

theorem screenA101300Block01728_01760 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01728 screenA101300Boundary01760 screenA101300Rows01728_01760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 1728 screenA101300Rows01728_01760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows01760_01792 : List CellEndpoint := [
  ⟨4148363,4393595⟩,
  ⟨4148103,4393348⟩,
  ⟨4147843,4393101⟩,
  ⟨4147584,4392855⟩,
  ⟨4147324,4392608⟩,
  ⟨4147065,4392362⟩,
  ⟨4146805,4392115⟩,
  ⟨4146546,4391869⟩,
  ⟨4146287,4391623⟩,
  ⟨4146028,4391378⟩,
  ⟨4145769,4391132⟩,
  ⟨4145511,4390886⟩,
  ⟨4145252,4390641⟩,
  ⟨4144994,4390395⟩,
  ⟨4144735,4390150⟩,
  ⟨4144477,4389905⟩,
  ⟨4144219,4389660⟩,
  ⟨4143961,4389415⟩,
  ⟨4143704,4389171⟩,
  ⟨4143446,4388926⟩,
  ⟨4143188,4388682⟩,
  ⟨4142931,4388437⟩,
  ⟨4142674,4388193⟩,
  ⟨4142417,4387949⟩,
  ⟨4142160,4387705⟩,
  ⟨4141903,4387461⟩,
  ⟨4141646,4387217⟩,
  ⟨4141390,4386974⟩,
  ⟨4141133,4386730⟩,
  ⟨4140877,4386487⟩,
  ⟨4140621,4386244⟩,
  ⟨4140365,4386001⟩
]

theorem screenA101300Block01760_01792 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01760 screenA101300Boundary01792 screenA101300Rows01760_01792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 1760 screenA101300Rows01760_01792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows01792_01824 : List CellEndpoint := [
  ⟨4140109,4385758⟩,
  ⟨4139853,4385515⟩,
  ⟨4139597,4385272⟩,
  ⟨4139342,4385030⟩,
  ⟨4139086,4384787⟩,
  ⟨4138831,4384545⟩,
  ⟨4138576,4384303⟩,
  ⟨4138321,4384060⟩,
  ⟨4138066,4383818⟩,
  ⟨4137811,4383577⟩,
  ⟨4137556,4383335⟩,
  ⟨4137302,4383093⟩,
  ⟨4137047,4382852⟩,
  ⟨4136793,4382610⟩,
  ⟨4136539,4382369⟩,
  ⟨4136285,4382128⟩,
  ⟨4136031,4381887⟩,
  ⟨4135777,4381646⟩,
  ⟨4135524,4381405⟩,
  ⟨4135270,4381165⟩,
  ⟨4135017,4380924⟩,
  ⟨4134763,4380684⟩,
  ⟨4134510,4380443⟩,
  ⟨4134257,4380203⟩,
  ⟨4134004,4379963⟩,
  ⟨4133752,4379723⟩,
  ⟨4133499,4379483⟩,
  ⟨4133246,4379244⟩,
  ⟨4132994,4379004⟩,
  ⟨4132742,4378765⟩,
  ⟨4132490,4378525⟩,
  ⟨4132238,4378286⟩
]

theorem screenA101300Block01792_01824 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01792 screenA101300Boundary01824 screenA101300Rows01792_01824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 1792 screenA101300Rows01792_01824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows01824_01856 : List CellEndpoint := [
  ⟨4131986,4378047⟩,
  ⟨4131734,4377808⟩,
  ⟨4131482,4377569⟩,
  ⟨4131231,4377330⟩,
  ⟨4130979,4377092⟩,
  ⟨4130728,4376853⟩,
  ⟨4130477,4376615⟩,
  ⟨4130226,4376377⟩,
  ⟨4129975,4376139⟩,
  ⟨4129724,4375901⟩,
  ⟨4129473,4375663⟩,
  ⟨4129223,4375425⟩,
  ⟨4128972,4375187⟩,
  ⟨4128722,4374950⟩,
  ⟨4128472,4374712⟩,
  ⟨4128222,4374475⟩,
  ⟨4127972,4374238⟩,
  ⟨4127722,4374001⟩,
  ⟨4127473,4373764⟩,
  ⟨4127223,4373527⟩,
  ⟨4126974,4373290⟩,
  ⟨4126724,4373053⟩,
  ⟨4126475,4372817⟩,
  ⟨4126226,4372581⟩,
  ⟨4125977,4372344⟩,
  ⟨4125728,4372108⟩,
  ⟨4125479,4371872⟩,
  ⟨4125231,4371636⟩,
  ⟨4124982,4371400⟩,
  ⟨4124734,4371165⟩,
  ⟨4124486,4370929⟩,
  ⟨4124238,4370694⟩
]

theorem screenA101300Block01824_01856 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01824 screenA101300Boundary01856 screenA101300Rows01824_01856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 1824 screenA101300Rows01824_01856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows01856_01888 : List CellEndpoint := [
  ⟨4123990,4370458⟩,
  ⟨4123742,4370223⟩,
  ⟨4123494,4369988⟩,
  ⟨4123246,4369753⟩,
  ⟨4122999,4369518⟩,
  ⟨4122751,4369283⟩,
  ⟨4122504,4369049⟩,
  ⟨4122257,4368814⟩,
  ⟨4122010,4368580⟩,
  ⟨4121763,4368345⟩,
  ⟨4121516,4368111⟩,
  ⟨4121270,4367877⟩,
  ⟨4121023,4367643⟩,
  ⟨4120777,4367409⟩,
  ⟨4120530,4367176⟩,
  ⟨4120284,4366942⟩,
  ⟨4120038,4366708⟩,
  ⟨4119792,4366475⟩,
  ⟨4119546,4366242⟩,
  ⟨4119300,4366009⟩,
  ⟨4119055,4365775⟩,
  ⟨4118809,4365543⟩,
  ⟨4118564,4365310⟩,
  ⟨4118319,4365077⟩,
  ⟨4118074,4364844⟩,
  ⟨4117829,4364612⟩,
  ⟨4117584,4364379⟩,
  ⟨4117339,4364147⟩,
  ⟨4117094,4363915⟩,
  ⟨4116850,4363683⟩,
  ⟨4116605,4363451⟩,
  ⟨4116361,4363219⟩
]

theorem screenA101300Block01856_01888 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01856 screenA101300Boundary01888 screenA101300Rows01856_01888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 1856 screenA101300Rows01856_01888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows01888_01920 : List CellEndpoint := [
  ⟨4116117,4362988⟩,
  ⟨4115872,4362756⟩,
  ⟨4115628,4362524⟩,
  ⟨4115385,4362293⟩,
  ⟨4115141,4362062⟩,
  ⟨4114897,4361831⟩,
  ⟨4114654,4361600⟩,
  ⟨4114410,4361369⟩,
  ⟨4114167,4361138⟩,
  ⟨4113924,4360907⟩,
  ⟨4113681,4360676⟩,
  ⟨4113438,4360446⟩,
  ⟨4113195,4360216⟩,
  ⟨4112952,4359985⟩,
  ⟨4112710,4359755⟩,
  ⟨4112467,4359525⟩,
  ⟨4112225,4359295⟩,
  ⟨4111983,4359065⟩,
  ⟨4111740,4358836⟩,
  ⟨4111498,4358606⟩,
  ⟨4111257,4358376⟩,
  ⟨4111015,4358147⟩,
  ⟨4110773,4357918⟩,
  ⟨4110531,4357689⟩,
  ⟨4110290,4357460⟩,
  ⟨4110049,4357231⟩,
  ⟨4109807,4357002⟩,
  ⟨4109566,4356773⟩,
  ⟨4109325,4356544⟩,
  ⟨4109084,4356316⟩,
  ⟨4108844,4356087⟩,
  ⟨4108603,4355859⟩
]

theorem screenA101300Block01888_01920 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01888 screenA101300Boundary01920 screenA101300Rows01888_01920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 1888 screenA101300Rows01888_01920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows01920_01952 : List CellEndpoint := [
  ⟨4108362,4355631⟩,
  ⟨4108122,4355403⟩,
  ⟨4107882,4355175⟩,
  ⟨4107641,4354947⟩,
  ⟨4107401,4354719⟩,
  ⟨4107161,4354491⟩,
  ⟨4106921,4354264⟩,
  ⟨4106682,4354036⟩,
  ⟨4106442,4353809⟩,
  ⟨4106202,4353582⟩,
  ⟨4105963,4353355⟩,
  ⟨4105724,4353128⟩,
  ⟨4105484,4352901⟩,
  ⟨4105245,4352674⟩,
  ⟨4105006,4352447⟩,
  ⟨4104768,4352221⟩,
  ⟨4104529,4351994⟩,
  ⟨4104290,4351768⟩,
  ⟨4104052,4351542⟩,
  ⟨4103813,4351315⟩,
  ⟨4103575,4351089⟩,
  ⟨4103337,4350863⟩,
  ⟨4103098,4350637⟩,
  ⟨4102860,4350412⟩,
  ⟨4102623,4350186⟩,
  ⟨4102385,4349961⟩,
  ⟨4102147,4349735⟩,
  ⟨4101910,4349510⟩,
  ⟨4101672,4349285⟩,
  ⟨4101435,4349059⟩,
  ⟨4101198,4348834⟩,
  ⟨4100960,4348610⟩
]

theorem screenA101300Block01920_01952 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01920 screenA101300Boundary01952 screenA101300Rows01920_01952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 1920 screenA101300Rows01920_01952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows01952_01984 : List CellEndpoint := [
  ⟨4100723,4348385⟩,
  ⟨4100486,4348160⟩,
  ⟨4100250,4347935⟩,
  ⟨4100013,4347711⟩,
  ⟨4099776,4347487⟩,
  ⟨4099540,4347262⟩,
  ⟨4099304,4347038⟩,
  ⟨4099067,4346814⟩,
  ⟨4098831,4346590⟩,
  ⟨4098595,4346366⟩,
  ⟨4098359,4346142⟩,
  ⟨4098123,4345919⟩,
  ⟨4097888,4345695⟩,
  ⟨4097652,4345472⟩,
  ⟨4097417,4345248⟩,
  ⟨4097181,4345025⟩,
  ⟨4096946,4344802⟩,
  ⟨4096711,4344579⟩,
  ⟨4096476,4344356⟩,
  ⟨4096241,4344133⟩,
  ⟨4096006,4343910⟩,
  ⟨4095771,4343688⟩,
  ⟨4095536,4343465⟩,
  ⟨4095302,4343243⟩,
  ⟨4095068,4343021⟩,
  ⟨4094833,4342798⟩,
  ⟨4094599,4342576⟩,
  ⟨4094365,4342354⟩,
  ⟨4094131,4342132⟩,
  ⟨4093897,4341910⟩,
  ⟨4093663,4341689⟩,
  ⟨4093430,4341467⟩
]

theorem screenA101300Block01952_01984 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01952 screenA101300Boundary01984 screenA101300Rows01952_01984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 1952 screenA101300Rows01952_01984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows01984_02016 : List CellEndpoint := [
  ⟨4093196,4341246⟩,
  ⟨4092962,4341024⟩,
  ⟨4092729,4340803⟩,
  ⟨4092496,4340582⟩,
  ⟨4092263,4340361⟩,
  ⟨4092030,4340140⟩,
  ⟨4091797,4339919⟩,
  ⟨4091564,4339698⟩,
  ⟨4091331,4339477⟩,
  ⟨4091098,4339257⟩,
  ⟨4090866,4339036⟩,
  ⟨4090634,4338816⟩,
  ⟨4090401,4338595⟩,
  ⟨4090169,4338375⟩,
  ⟨4089937,4338155⟩,
  ⟨4089705,4337935⟩,
  ⟨4089473,4337715⟩,
  ⟨4089241,4337495⟩,
  ⟨4089009,4337276⟩,
  ⟨4088778,4337056⟩,
  ⟨4088546,4336837⟩,
  ⟨4088315,4336617⟩,
  ⟨4088084,4336398⟩,
  ⟨4087853,4336179⟩,
  ⟨4087621,4335959⟩,
  ⟨4087391,4335740⟩,
  ⟨4087160,4335522⟩,
  ⟨4086929,4335303⟩,
  ⟨4086698,4335084⟩,
  ⟨4086468,4334865⟩,
  ⟨4086237,4334647⟩,
  ⟨4086007,4334429⟩
]

theorem screenA101300Block01984_02016 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01984 screenA101300Boundary02016 screenA101300Rows01984_02016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 1984 screenA101300Rows01984_02016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows02016_02048 : List CellEndpoint := [
  ⟨4085777,4334210⟩,
  ⟨4085546,4333992⟩,
  ⟨4085316,4333774⟩,
  ⟨4085086,4333556⟩,
  ⟨4084857,4333338⟩,
  ⟨4084627,4333120⟩,
  ⟨4084397,4332902⟩,
  ⟨4084168,4332685⟩,
  ⟨4083938,4332467⟩,
  ⟨4083709,4332250⟩,
  ⟨4083480,4332032⟩,
  ⟨4083251,4331815⟩,
  ⟨4083022,4331598⟩,
  ⟨4082793,4331381⟩,
  ⟨4082564,4331164⟩,
  ⟨4082335,4330947⟩,
  ⟨4082106,4330730⟩,
  ⟨4081878,4330514⟩,
  ⟨4081649,4330297⟩,
  ⟨4081421,4330081⟩,
  ⟨4081193,4329864⟩,
  ⟨4080965,4329648⟩,
  ⟨4080737,4329432⟩,
  ⟨4080509,4329216⟩,
  ⟨4080281,4329000⟩,
  ⟨4080053,4328784⟩,
  ⟨4079826,4328568⟩,
  ⟨4079598,4328352⟩,
  ⟨4079371,4328137⟩,
  ⟨4079143,4327921⟩,
  ⟨4078916,4327706⟩,
  ⟨4078689,4327491⟩
]

theorem screenA101300Block02016_02048 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02016 screenA101300Boundary02048 screenA101300Rows02016_02048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 2016 screenA101300Rows02016_02048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows01536_01600 : List CellEndpoint := screenA101300Rows01536_01568++screenA101300Rows01568_01600
theorem screenA101300Block01536_01600 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01536 screenA101300Boundary01600 screenA101300Rows01536_01600 :=
  screenA101300Block01536_01568.append screenA101300Block01568_01600

def screenA101300Rows01600_01664 : List CellEndpoint := screenA101300Rows01600_01632++screenA101300Rows01632_01664
theorem screenA101300Block01600_01664 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01600 screenA101300Boundary01664 screenA101300Rows01600_01664 :=
  screenA101300Block01600_01632.append screenA101300Block01632_01664

def screenA101300Rows01536_01664 : List CellEndpoint := screenA101300Rows01536_01600++screenA101300Rows01600_01664
theorem screenA101300Block01536_01664 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01536 screenA101300Boundary01664 screenA101300Rows01536_01664 :=
  screenA101300Block01536_01600.append screenA101300Block01600_01664

def screenA101300Rows01664_01728 : List CellEndpoint := screenA101300Rows01664_01696++screenA101300Rows01696_01728
theorem screenA101300Block01664_01728 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01664 screenA101300Boundary01728 screenA101300Rows01664_01728 :=
  screenA101300Block01664_01696.append screenA101300Block01696_01728

def screenA101300Rows01728_01792 : List CellEndpoint := screenA101300Rows01728_01760++screenA101300Rows01760_01792
theorem screenA101300Block01728_01792 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01728 screenA101300Boundary01792 screenA101300Rows01728_01792 :=
  screenA101300Block01728_01760.append screenA101300Block01760_01792

def screenA101300Rows01664_01792 : List CellEndpoint := screenA101300Rows01664_01728++screenA101300Rows01728_01792
theorem screenA101300Block01664_01792 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01664 screenA101300Boundary01792 screenA101300Rows01664_01792 :=
  screenA101300Block01664_01728.append screenA101300Block01728_01792

def screenA101300Rows01536_01792 : List CellEndpoint := screenA101300Rows01536_01664++screenA101300Rows01664_01792
theorem screenA101300Block01536_01792 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01536 screenA101300Boundary01792 screenA101300Rows01536_01792 :=
  screenA101300Block01536_01664.append screenA101300Block01664_01792

def screenA101300Rows01792_01856 : List CellEndpoint := screenA101300Rows01792_01824++screenA101300Rows01824_01856
theorem screenA101300Block01792_01856 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01792 screenA101300Boundary01856 screenA101300Rows01792_01856 :=
  screenA101300Block01792_01824.append screenA101300Block01824_01856

def screenA101300Rows01856_01920 : List CellEndpoint := screenA101300Rows01856_01888++screenA101300Rows01888_01920
theorem screenA101300Block01856_01920 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01856 screenA101300Boundary01920 screenA101300Rows01856_01920 :=
  screenA101300Block01856_01888.append screenA101300Block01888_01920

def screenA101300Rows01792_01920 : List CellEndpoint := screenA101300Rows01792_01856++screenA101300Rows01856_01920
theorem screenA101300Block01792_01920 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01792 screenA101300Boundary01920 screenA101300Rows01792_01920 :=
  screenA101300Block01792_01856.append screenA101300Block01856_01920

def screenA101300Rows01920_01984 : List CellEndpoint := screenA101300Rows01920_01952++screenA101300Rows01952_01984
theorem screenA101300Block01920_01984 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01920 screenA101300Boundary01984 screenA101300Rows01920_01984 :=
  screenA101300Block01920_01952.append screenA101300Block01952_01984

def screenA101300Rows01984_02048 : List CellEndpoint := screenA101300Rows01984_02016++screenA101300Rows02016_02048
theorem screenA101300Block01984_02048 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01984 screenA101300Boundary02048 screenA101300Rows01984_02048 :=
  screenA101300Block01984_02016.append screenA101300Block02016_02048

def screenA101300Rows01920_02048 : List CellEndpoint := screenA101300Rows01920_01984++screenA101300Rows01984_02048
theorem screenA101300Block01920_02048 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01920 screenA101300Boundary02048 screenA101300Rows01920_02048 :=
  screenA101300Block01920_01984.append screenA101300Block01984_02048

def screenA101300Rows01792_02048 : List CellEndpoint := screenA101300Rows01792_01920++screenA101300Rows01920_02048
theorem screenA101300Block01792_02048 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01792 screenA101300Boundary02048 screenA101300Rows01792_02048 :=
  screenA101300Block01792_01920.append screenA101300Block01920_02048

def screenA101300Rows01536_02048 : List CellEndpoint := screenA101300Rows01536_01792++screenA101300Rows01792_02048
theorem screenA101300Block01536_02048 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01536 screenA101300Boundary02048 screenA101300Rows01536_02048 :=
  screenA101300Block01536_01792.append screenA101300Block01792_02048

end V8.RealModel.ScreenGrid
