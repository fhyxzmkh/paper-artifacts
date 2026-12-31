import V8Math.ScreenA135500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA135500Rows01024_01056 : List CellEndpoint := [
  ⟨4456221,4686800⟩,
  ⟨4455803,4686401⟩,
  ⟨4455385,4686001⟩,
  ⟨4454967,4685602⟩,
  ⟨4454550,4685204⟩,
  ⟨4454133,4684805⟩,
  ⟨4453717,4684408⟩,
  ⟨4453300,4684010⟩,
  ⟨4452885,4683613⟩,
  ⟨4452469,4683216⟩,
  ⟨4452054,4682819⟩,
  ⟨4451640,4682423⟩,
  ⟨4451225,4682027⟩,
  ⟨4450811,4681632⟩,
  ⟨4450398,4681237⟩,
  ⟨4449985,4680842⟩,
  ⟨4449572,4680448⟩,
  ⟨4449159,4680054⟩,
  ⟨4448747,4679660⟩,
  ⟨4448336,4679266⟩,
  ⟨4447924,4678873⟩,
  ⟨4447513,4678481⟩,
  ⟨4447102,4678088⟩,
  ⟨4446692,4677696⟩,
  ⟨4446282,4677305⟩,
  ⟨4445873,4676914⟩,
  ⟨4445463,4676523⟩,
  ⟨4445054,4676132⟩,
  ⟨4444646,4675742⟩,
  ⟨4444238,4675352⟩,
  ⟨4443830,4674962⟩,
  ⟨4443422,4674573⟩
]

theorem screenA135500Block01024_01056 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01024 screenA135500Boundary01056 screenA135500Rows01024_01056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 1024 screenA135500Rows01024_01056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows01056_01088 : List CellEndpoint := [
  ⟨4443015,4674184⟩,
  ⟨4442609,4673795⟩,
  ⟨4442202,4673407⟩,
  ⟨4441796,4673019⟩,
  ⟨4441390,4672632⟩,
  ⟨4440985,4672244⟩,
  ⟨4440580,4671858⟩,
  ⟨4440175,4671471⟩,
  ⟨4439771,4671085⟩,
  ⟨4439367,4670699⟩,
  ⟨4438963,4670313⟩,
  ⟨4438560,4669928⟩,
  ⟨4438157,4669543⟩,
  ⟨4437754,4669159⟩,
  ⟨4437352,4668774⟩,
  ⟨4436950,4668391⟩,
  ⟨4436549,4668007⟩,
  ⟨4436147,4667624⟩,
  ⟨4435746,4667241⟩,
  ⟨4435346,4666858⟩,
  ⟨4434946,4666476⟩,
  ⟨4434546,4666094⟩,
  ⟨4434146,4665712⟩,
  ⟨4433747,4665331⟩,
  ⟨4433348,4664950⟩,
  ⟨4432950,4664570⟩,
  ⟨4432551,4664189⟩,
  ⟨4432153,4663809⟩,
  ⟨4431756,4663430⟩,
  ⟨4431359,4663050⟩,
  ⟨4430962,4662671⟩,
  ⟨4430565,4662292⟩
]

theorem screenA135500Block01056_01088 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01056 screenA135500Boundary01088 screenA135500Rows01056_01088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 1056 screenA135500Rows01056_01088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows01088_01120 : List CellEndpoint := [
  ⟨4430169,4661914⟩,
  ⟨4429773,4661536⟩,
  ⟨4429378,4661158⟩,
  ⟨4428982,4660781⟩,
  ⟨4428588,4660404⟩,
  ⟨4428193,4660027⟩,
  ⟨4427799,4659650⟩,
  ⟨4427405,4659274⟩,
  ⟨4427011,4658898⟩,
  ⟨4426618,4658523⟩,
  ⟨4426225,4658148⟩,
  ⟨4425833,4657773⟩,
  ⟨4425440,4657398⟩,
  ⟨4425048,4657024⟩,
  ⟨4424657,4656650⟩,
  ⟨4424265,4656276⟩,
  ⟨4423874,4655903⟩,
  ⟨4423484,4655530⟩,
  ⟨4423093,4655157⟩,
  ⟨4422703,4654785⟩,
  ⟨4422314,4654413⟩,
  ⟨4421924,4654041⟩,
  ⟨4421535,4653669⟩,
  ⟨4421147,4653298⟩,
  ⟨4420758,4652927⟩,
  ⟨4420370,4652557⟩,
  ⟨4419982,4652186⟩,
  ⟨4419595,4651816⟩,
  ⟨4419208,4651447⟩,
  ⟨4418821,4651077⟩,
  ⟨4418434,4650708⟩,
  ⟨4418048,4650340⟩
]

theorem screenA135500Block01088_01120 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01088 screenA135500Boundary01120 screenA135500Rows01088_01120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 1088 screenA135500Rows01088_01120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows01120_01152 : List CellEndpoint := [
  ⟨4417662,4649971⟩,
  ⟨4417277,4649603⟩,
  ⟨4416891,4649235⟩,
  ⟨4416506,4648868⟩,
  ⟨4416122,4648500⟩,
  ⟨4415737,4648133⟩,
  ⟨4415353,4647767⟩,
  ⟨4414970,4647401⟩,
  ⟨4414586,4647034⟩,
  ⟨4414203,4646669⟩,
  ⟨4413820,4646303⟩,
  ⟨4413438,4645938⟩,
  ⟨4413056,4645573⟩,
  ⟨4412674,4645209⟩,
  ⟨4412292,4644844⟩,
  ⟨4411911,4644480⟩,
  ⟨4411530,4644117⟩,
  ⟨4411149,4643753⟩,
  ⟨4410769,4643390⟩,
  ⟨4410389,4643028⟩,
  ⟨4410009,4642665⟩,
  ⟨4409630,4642303⟩,
  ⟨4409251,4641941⟩,
  ⟨4408872,4641579⟩,
  ⟨4408493,4641218⟩,
  ⟨4408115,4640857⟩,
  ⟨4407737,4640496⟩,
  ⟨4407360,4640136⟩,
  ⟨4406982,4639775⟩,
  ⟨4406605,4639416⟩,
  ⟨4406229,4639056⟩,
  ⟨4405852,4638697⟩
]

theorem screenA135500Block01120_01152 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01120 screenA135500Boundary01152 screenA135500Rows01120_01152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 1120 screenA135500Rows01120_01152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows01152_01184 : List CellEndpoint := [
  ⟨4405476,4638338⟩,
  ⟨4405100,4637979⟩,
  ⟨4404725,4637620⟩,
  ⟨4404349,4637262⟩,
  ⟨4403974,4636904⟩,
  ⟨4403600,4636547⟩,
  ⟨4403225,4636189⟩,
  ⟨4402851,4635832⟩,
  ⟨4402478,4635476⟩,
  ⟨4402104,4635119⟩,
  ⟨4401731,4634763⟩,
  ⟨4401358,4634407⟩,
  ⟨4400985,4634051⟩,
  ⟨4400613,4633696⟩,
  ⟨4400241,4633341⟩,
  ⟨4399869,4632986⟩,
  ⟨4399498,4632632⟩,
  ⟨4399127,4632277⟩,
  ⟨4398756,4631923⟩,
  ⟨4398385,4631570⟩,
  ⟨4398015,4631216⟩,
  ⟨4397645,4630863⟩,
  ⟨4397275,4630510⟩,
  ⟨4396906,4630158⟩,
  ⟨4396537,4629805⟩,
  ⟨4396168,4629453⟩,
  ⟨4395799,4629102⟩,
  ⟨4395431,4628750⟩,
  ⟨4395063,4628399⟩,
  ⟨4394695,4628048⟩,
  ⟨4394328,4627697⟩,
  ⟨4393961,4627347⟩
]

theorem screenA135500Block01152_01184 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01152 screenA135500Boundary01184 screenA135500Rows01152_01184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 1152 screenA135500Rows01152_01184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows01184_01216 : List CellEndpoint := [
  ⟨4393594,4626997⟩,
  ⟨4393227,4626647⟩,
  ⟨4392861,4626297⟩,
  ⟨4392495,4625948⟩,
  ⟨4392129,4625599⟩,
  ⟨4391764,4625250⟩,
  ⟨4391398,4624902⟩,
  ⟨4391034,4624554⟩,
  ⟨4390669,4624206⟩,
  ⟨4390305,4623858⟩,
  ⟨4389940,4623511⟩,
  ⟨4389577,4623163⟩,
  ⟨4389213,4622816⟩,
  ⟨4388850,4622470⟩,
  ⟨4388487,4622123⟩,
  ⟨4388124,4621777⟩,
  ⟨4387762,4621432⟩,
  ⟨4387400,4621086⟩,
  ⟨4387038,4620741⟩,
  ⟨4386676,4620396⟩,
  ⟨4386315,4620051⟩,
  ⟨4385954,4619706⟩,
  ⟨4385593,4619362⟩,
  ⟨4385232,4619018⟩,
  ⟨4384872,4618674⟩,
  ⟨4384512,4618331⟩,
  ⟨4384153,4617988⟩,
  ⟨4383793,4617645⟩,
  ⟨4383434,4617302⟩,
  ⟨4383075,4616960⟩,
  ⟨4382716,4616617⟩,
  ⟨4382358,4616276⟩
]

theorem screenA135500Block01184_01216 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01184 screenA135500Boundary01216 screenA135500Rows01184_01216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 1184 screenA135500Rows01184_01216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows01216_01248 : List CellEndpoint := [
  ⟨4382000,4615934⟩,
  ⟨4381642,4615592⟩,
  ⟨4381285,4615251⟩,
  ⟨4380927,4614910⟩,
  ⟨4380570,4614570⟩,
  ⟨4380213,4614229⟩,
  ⟨4379857,4613889⟩,
  ⟨4379501,4613549⟩,
  ⟨4379145,4613210⟩,
  ⟨4378789,4612871⟩,
  ⟨4378434,4612531⟩,
  ⟨4378078,4612193⟩,
  ⟨4377724,4611854⟩,
  ⟨4377369,4611516⟩,
  ⟨4377015,4611178⟩,
  ⟨4376660,4610840⟩,
  ⟨4376307,4610502⟩,
  ⟨4375953,4610165⟩,
  ⟨4375600,4609828⟩,
  ⟨4375247,4609491⟩,
  ⟨4374894,4609154⟩,
  ⟨4374541,4608818⟩,
  ⟨4374189,4608482⟩,
  ⟨4373837,4608146⟩,
  ⟨4373485,4607810⟩,
  ⟨4373133,4607475⟩,
  ⟨4372782,4607140⟩,
  ⟨4372431,4606805⟩,
  ⟨4372080,4606471⟩,
  ⟨4371730,4606136⟩,
  ⟨4371380,4605802⟩,
  ⟨4371030,4605468⟩
]

theorem screenA135500Block01216_01248 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01216 screenA135500Boundary01248 screenA135500Rows01216_01248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 1216 screenA135500Rows01216_01248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows01248_01280 : List CellEndpoint := [
  ⟨4370680,4605135⟩,
  ⟨4370330,4604801⟩,
  ⟨4369981,4604468⟩,
  ⟨4369632,4604135⟩,
  ⟨4369283,4603803⟩,
  ⟨4368935,4603470⟩,
  ⟨4368587,4603138⟩,
  ⟨4368239,4602806⟩,
  ⟨4367891,4602475⟩,
  ⟨4367544,4602143⟩,
  ⟨4367196,4601812⟩,
  ⟨4366849,4601481⟩,
  ⟨4366503,4601150⟩,
  ⟨4366156,4600820⟩,
  ⟨4365810,4600490⟩,
  ⟨4365464,4600160⟩,
  ⟨4365118,4599830⟩,
  ⟨4364773,4599500⟩,
  ⟨4364428,4599171⟩,
  ⟨4364083,4598842⟩,
  ⟨4363738,4598513⟩,
  ⟨4363393,4598185⟩,
  ⟨4363049,4597857⟩,
  ⟨4362705,4597528⟩,
  ⟨4362362,4597201⟩,
  ⟨4362018,4596873⟩,
  ⟨4361675,4596546⟩,
  ⟨4361332,4596219⟩,
  ⟨4360989,4595892⟩,
  ⟨4360646,4595565⟩,
  ⟨4360304,4595239⟩,
  ⟨4359962,4594912⟩
]

theorem screenA135500Block01248_01280 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01248 screenA135500Boundary01280 screenA135500Rows01248_01280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 1248 screenA135500Rows01248_01280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows01280_01312 : List CellEndpoint := [
  ⟨4359620,4594586⟩,
  ⟨4359279,4594261⟩,
  ⟨4358938,4593935⟩,
  ⟨4358596,4593610⟩,
  ⟨4358256,4593285⟩,
  ⟨4357915,4592960⟩,
  ⟨4357575,4592636⟩,
  ⟨4357235,4592311⟩,
  ⟨4356895,4591987⟩,
  ⟨4356555,4591663⟩,
  ⟨4356216,4591340⟩,
  ⟨4355877,4591016⟩,
  ⟨4355538,4590693⟩,
  ⟨4355199,4590370⟩,
  ⟨4354861,4590047⟩,
  ⟨4354522,4589725⟩,
  ⟨4354184,4589403⟩,
  ⟨4353847,4589081⟩,
  ⟨4353509,4588759⟩,
  ⟨4353172,4588437⟩,
  ⟨4352835,4588116⟩,
  ⟨4352498,4587795⟩,
  ⟨4352162,4587474⟩,
  ⟨4351825,4587153⟩,
  ⟨4351489,4586833⟩,
  ⟨4351153,4586512⟩,
  ⟨4350818,4586192⟩,
  ⟨4350482,4585873⟩,
  ⟨4350147,4585553⟩,
  ⟨4349812,4585234⟩,
  ⟨4349478,4584915⟩,
  ⟨4349143,4584596⟩
]

theorem screenA135500Block01280_01312 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01280 screenA135500Boundary01312 screenA135500Rows01280_01312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 1280 screenA135500Rows01280_01312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows01312_01344 : List CellEndpoint := [
  ⟨4348809,4584277⟩,
  ⟨4348475,4583959⟩,
  ⟨4348141,4583640⟩,
  ⟨4347808,4583322⟩,
  ⟨4347474,4583005⟩,
  ⟨4347141,4582687⟩,
  ⟨4346808,4582370⟩,
  ⟨4346476,4582053⟩,
  ⟨4346143,4581736⟩,
  ⟨4345811,4581419⟩,
  ⟨4345479,4581103⟩,
  ⟨4345148,4580786⟩,
  ⟨4344816,4580470⟩,
  ⟨4344485,4580155⟩,
  ⟨4344154,4579839⟩,
  ⟨4343823,4579524⟩,
  ⟨4343493,4579208⟩,
  ⟨4343162,4578894⟩,
  ⟨4342832,4578579⟩,
  ⟨4342502,4578264⟩,
  ⟨4342173,4577950⟩,
  ⟨4341843,4577636⟩,
  ⟨4341514,4577322⟩,
  ⟨4341185,4577009⟩,
  ⟨4340856,4576695⟩,
  ⟨4340528,4576382⟩,
  ⟨4340199,4576069⟩,
  ⟨4339871,4575756⟩,
  ⟨4339543,4575444⟩,
  ⟨4339216,4575131⟩,
  ⟨4338888,4574819⟩,
  ⟨4338561,4574507⟩
]

theorem screenA135500Block01312_01344 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01312 screenA135500Boundary01344 screenA135500Rows01312_01344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 1312 screenA135500Rows01312_01344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows01344_01376 : List CellEndpoint := [
  ⟨4338234,4574196⟩,
  ⟨4337907,4573884⟩,
  ⟨4337581,4573573⟩,
  ⟨4337254,4573262⟩,
  ⟨4336928,4572951⟩,
  ⟨4336602,4572640⟩,
  ⟨4336277,4572330⟩,
  ⟨4335951,4572020⟩,
  ⟨4335626,4571709⟩,
  ⟨4335301,4571400⟩,
  ⟨4334976,4571090⟩,
  ⟨4334652,4570781⟩,
  ⟨4334327,4570472⟩,
  ⟨4334003,4570163⟩,
  ⟨4333679,4569854⟩,
  ⟨4333355,4569545⟩,
  ⟨4333032,4569237⟩,
  ⟨4332709,4568929⟩,
  ⟨4332386,4568621⟩,
  ⟨4332063,4568313⟩,
  ⟨4331740,4568006⟩,
  ⟨4331418,4567698⟩,
  ⟨4331095,4567391⟩,
  ⟨4330773,4567084⟩,
  ⟨4330452,4566778⟩,
  ⟨4330130,4566471⟩,
  ⟨4329809,4566165⟩,
  ⟨4329488,4565859⟩,
  ⟨4329167,4565553⟩,
  ⟨4328846,4565247⟩,
  ⟨4328525,4564942⟩,
  ⟨4328205,4564636⟩
]

theorem screenA135500Block01344_01376 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01344 screenA135500Boundary01376 screenA135500Rows01344_01376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 1344 screenA135500Rows01344_01376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows01376_01408 : List CellEndpoint := [
  ⟨4327885,4564331⟩,
  ⟨4327565,4564027⟩,
  ⟨4327246,4563722⟩,
  ⟨4326926,4563417⟩,
  ⟨4326607,4563113⟩,
  ⟨4326288,4562809⟩,
  ⟨4325969,4562505⟩,
  ⟨4325650,4562202⟩,
  ⟨4325332,4561898⟩,
  ⟨4325014,4561595⟩,
  ⟨4324696,4561292⟩,
  ⟨4324378,4560989⟩,
  ⟨4324060,4560686⟩,
  ⟨4323743,4560384⟩,
  ⟨4323426,4560082⟩,
  ⟨4323109,4559780⟩,
  ⟨4322792,4559478⟩,
  ⟨4322476,4559176⟩,
  ⟨4322159,4558875⟩,
  ⟨4321843,4558573⟩,
  ⟨4321527,4558272⟩,
  ⟨4321211,4557972⟩,
  ⟨4320896,4557671⟩,
  ⟨4320581,4557370⟩,
  ⟨4320266,4557070⟩,
  ⟨4319951,4556770⟩,
  ⟨4319636,4556470⟩,
  ⟨4319321,4556171⟩,
  ⟨4319007,4555871⟩,
  ⟨4318693,4555572⟩,
  ⟨4318379,4555273⟩,
  ⟨4318065,4554974⟩
]

theorem screenA135500Block01376_01408 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01376 screenA135500Boundary01408 screenA135500Rows01376_01408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 1376 screenA135500Rows01376_01408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows01408_01440 : List CellEndpoint := [
  ⟨4317752,4554675⟩,
  ⟨4317439,4554377⟩,
  ⟨4317126,4554078⟩,
  ⟨4316813,4553780⟩,
  ⟨4316500,4553482⟩,
  ⟨4316188,4553184⟩,
  ⟨4315875,4552887⟩,
  ⟨4315563,4552590⟩,
  ⟨4315251,4552292⟩,
  ⟨4314940,4551995⟩,
  ⟨4314628,4551699⟩,
  ⟨4314317,4551402⟩,
  ⟨4314006,4551106⟩,
  ⟨4313695,4550809⟩,
  ⟨4313384,4550513⟩,
  ⟨4313074,4550218⟩,
  ⟨4312763,4549922⟩,
  ⟨4312453,4549627⟩,
  ⟨4312143,4549331⟩,
  ⟨4311834,4549036⟩,
  ⟨4311524,4548741⟩,
  ⟨4311215,4548447⟩,
  ⟨4310906,4548152⟩,
  ⟨4310597,4547858⟩,
  ⟨4310288,4547564⟩,
  ⟨4309980,4547270⟩,
  ⟨4309671,4546976⟩,
  ⟨4309363,4546682⟩,
  ⟨4309055,4546389⟩,
  ⟨4308747,4546096⟩,
  ⟨4308440,4545803⟩,
  ⟨4308133,4545510⟩
]

theorem screenA135500Block01408_01440 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01408 screenA135500Boundary01440 screenA135500Rows01408_01440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 1408 screenA135500Rows01408_01440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows01440_01472 : List CellEndpoint := [
  ⟨4307825,4545217⟩,
  ⟨4307518,4544925⟩,
  ⟨4307212,4544633⟩,
  ⟨4306905,4544341⟩,
  ⟨4306599,4544049⟩,
  ⟨4306292,4543757⟩,
  ⟨4305986,4543466⟩,
  ⟨4305681,4543174⟩,
  ⟨4305375,4542883⟩,
  ⟨4305070,4542592⟩,
  ⟨4304764,4542301⟩,
  ⟨4304459,4542011⟩,
  ⟨4304154,4541720⟩,
  ⟨4303850,4541430⟩,
  ⟨4303545,4541140⟩,
  ⟨4303241,4540850⟩,
  ⟨4302937,4540561⟩,
  ⟨4302633,4540271⟩,
  ⟨4302329,4539982⟩,
  ⟨4302026,4539693⟩,
  ⟨4301722,4539404⟩,
  ⟨4301419,4539115⟩,
  ⟨4301116,4538826⟩,
  ⟨4300813,4538538⟩,
  ⟨4300511,4538250⟩,
  ⟨4300208,4537962⟩,
  ⟨4299906,4537674⟩,
  ⟨4299604,4537386⟩,
  ⟨4299302,4537098⟩,
  ⟨4299000,4536811⟩,
  ⟨4298699,4536524⟩,
  ⟨4298398,4536237⟩
]

theorem screenA135500Block01440_01472 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01440 screenA135500Boundary01472 screenA135500Rows01440_01472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 1440 screenA135500Rows01440_01472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows01472_01504 : List CellEndpoint := [
  ⟨4298097,4535950⟩,
  ⟨4297796,4535664⟩,
  ⟨4297495,4535377⟩,
  ⟨4297194,4535091⟩,
  ⟨4296894,4534805⟩,
  ⟨4296594,4534519⟩,
  ⟨4296294,4534233⟩,
  ⟨4295994,4533948⟩,
  ⟨4295694,4533662⟩,
  ⟨4295395,4533377⟩,
  ⟨4295096,4533092⟩,
  ⟨4294796,4532807⟩,
  ⟨4294498,4532522⟩,
  ⟨4294199,4532238⟩,
  ⟨4293900,4531954⟩,
  ⟨4293602,4531669⟩,
  ⟨4293304,4531385⟩,
  ⟨4293006,4531102⟩,
  ⟨4292708,4530818⟩,
  ⟨4292410,4530535⟩,
  ⟨4292113,4530251⟩,
  ⟨4291816,4529968⟩,
  ⟨4291518,4529685⟩,
  ⟨4291222,4529402⟩,
  ⟨4290925,4529120⟩,
  ⟨4290628,4528837⟩,
  ⟨4290332,4528555⟩,
  ⟨4290036,4528273⟩,
  ⟨4289740,4527991⟩,
  ⟨4289444,4527709⟩,
  ⟨4289148,4527428⟩,
  ⟨4288853,4527147⟩
]

theorem screenA135500Block01472_01504 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01472 screenA135500Boundary01504 screenA135500Rows01472_01504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 1472 screenA135500Rows01472_01504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows01504_01536 : List CellEndpoint := [
  ⟨4288557,4526865⟩,
  ⟨4288262,4526584⟩,
  ⟨4287967,4526303⟩,
  ⟨4287672,4526023⟩,
  ⟨4287378,4525742⟩,
  ⟨4287083,4525462⟩,
  ⟨4286789,4525182⟩,
  ⟨4286495,4524902⟩,
  ⟨4286201,4524622⟩,
  ⟨4285908,4524342⟩,
  ⟨4285614,4524063⟩,
  ⟨4285321,4523783⟩,
  ⟨4285027,4523504⟩,
  ⟨4284734,4523225⟩,
  ⟨4284442,4522946⟩,
  ⟨4284149,4522667⟩,
  ⟨4283856,4522389⟩,
  ⟨4283564,4522111⟩,
  ⟨4283272,4521832⟩,
  ⟨4282980,4521554⟩,
  ⟨4282688,4521277⟩,
  ⟨4282397,4520999⟩,
  ⟨4282105,4520721⟩,
  ⟨4281814,4520444⟩,
  ⟨4281523,4520167⟩,
  ⟨4281232,4519890⟩,
  ⟨4280941,4519613⟩,
  ⟨4280650,4519336⟩,
  ⟨4280360,4519060⟩,
  ⟨4280070,4518784⟩,
  ⟨4279780,4518507⟩,
  ⟨4279490,4518231⟩
]

theorem screenA135500Block01504_01536 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01504 screenA135500Boundary01536 screenA135500Rows01504_01536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 1504 screenA135500Rows01504_01536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows01024_01088 : List CellEndpoint := screenA135500Rows01024_01056++screenA135500Rows01056_01088
theorem screenA135500Block01024_01088 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01024 screenA135500Boundary01088 screenA135500Rows01024_01088 :=
  screenA135500Block01024_01056.append screenA135500Block01056_01088

def screenA135500Rows01088_01152 : List CellEndpoint := screenA135500Rows01088_01120++screenA135500Rows01120_01152
theorem screenA135500Block01088_01152 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01088 screenA135500Boundary01152 screenA135500Rows01088_01152 :=
  screenA135500Block01088_01120.append screenA135500Block01120_01152

def screenA135500Rows01024_01152 : List CellEndpoint := screenA135500Rows01024_01088++screenA135500Rows01088_01152
theorem screenA135500Block01024_01152 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01024 screenA135500Boundary01152 screenA135500Rows01024_01152 :=
  screenA135500Block01024_01088.append screenA135500Block01088_01152

def screenA135500Rows01152_01216 : List CellEndpoint := screenA135500Rows01152_01184++screenA135500Rows01184_01216
theorem screenA135500Block01152_01216 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01152 screenA135500Boundary01216 screenA135500Rows01152_01216 :=
  screenA135500Block01152_01184.append screenA135500Block01184_01216

def screenA135500Rows01216_01280 : List CellEndpoint := screenA135500Rows01216_01248++screenA135500Rows01248_01280
theorem screenA135500Block01216_01280 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01216 screenA135500Boundary01280 screenA135500Rows01216_01280 :=
  screenA135500Block01216_01248.append screenA135500Block01248_01280

def screenA135500Rows01152_01280 : List CellEndpoint := screenA135500Rows01152_01216++screenA135500Rows01216_01280
theorem screenA135500Block01152_01280 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01152 screenA135500Boundary01280 screenA135500Rows01152_01280 :=
  screenA135500Block01152_01216.append screenA135500Block01216_01280

def screenA135500Rows01024_01280 : List CellEndpoint := screenA135500Rows01024_01152++screenA135500Rows01152_01280
theorem screenA135500Block01024_01280 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01024 screenA135500Boundary01280 screenA135500Rows01024_01280 :=
  screenA135500Block01024_01152.append screenA135500Block01152_01280

def screenA135500Rows01280_01344 : List CellEndpoint := screenA135500Rows01280_01312++screenA135500Rows01312_01344
theorem screenA135500Block01280_01344 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01280 screenA135500Boundary01344 screenA135500Rows01280_01344 :=
  screenA135500Block01280_01312.append screenA135500Block01312_01344

def screenA135500Rows01344_01408 : List CellEndpoint := screenA135500Rows01344_01376++screenA135500Rows01376_01408
theorem screenA135500Block01344_01408 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01344 screenA135500Boundary01408 screenA135500Rows01344_01408 :=
  screenA135500Block01344_01376.append screenA135500Block01376_01408

def screenA135500Rows01280_01408 : List CellEndpoint := screenA135500Rows01280_01344++screenA135500Rows01344_01408
theorem screenA135500Block01280_01408 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01280 screenA135500Boundary01408 screenA135500Rows01280_01408 :=
  screenA135500Block01280_01344.append screenA135500Block01344_01408

def screenA135500Rows01408_01472 : List CellEndpoint := screenA135500Rows01408_01440++screenA135500Rows01440_01472
theorem screenA135500Block01408_01472 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01408 screenA135500Boundary01472 screenA135500Rows01408_01472 :=
  screenA135500Block01408_01440.append screenA135500Block01440_01472

def screenA135500Rows01472_01536 : List CellEndpoint := screenA135500Rows01472_01504++screenA135500Rows01504_01536
theorem screenA135500Block01472_01536 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01472 screenA135500Boundary01536 screenA135500Rows01472_01536 :=
  screenA135500Block01472_01504.append screenA135500Block01504_01536

def screenA135500Rows01408_01536 : List CellEndpoint := screenA135500Rows01408_01472++screenA135500Rows01472_01536
theorem screenA135500Block01408_01536 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01408 screenA135500Boundary01536 screenA135500Rows01408_01536 :=
  screenA135500Block01408_01472.append screenA135500Block01472_01536

def screenA135500Rows01280_01536 : List CellEndpoint := screenA135500Rows01280_01408++screenA135500Rows01408_01536
theorem screenA135500Block01280_01536 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01280 screenA135500Boundary01536 screenA135500Rows01280_01536 :=
  screenA135500Block01280_01408.append screenA135500Block01408_01536

def screenA135500Rows01024_01536 : List CellEndpoint := screenA135500Rows01024_01280++screenA135500Rows01280_01536
theorem screenA135500Block01024_01536 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01024 screenA135500Boundary01536 screenA135500Rows01024_01536 :=
  screenA135500Block01024_01280.append screenA135500Block01280_01536

end V8.RealModel.ScreenGrid
