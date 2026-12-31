import V8Math.ScreenA125000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA125000Rows01024_01056 : List CellEndpoint := [
  ⟨4438670,4670050⟩,
  ⟨4438250,4669648⟩,
  ⟨4437831,4669248⟩,
  ⟨4437412,4668847⟩,
  ⟨4436993,4668447⟩,
  ⟨4436575,4668048⟩,
  ⟨4436157,4667649⟩,
  ⟨4435739,4667250⟩,
  ⟨4435322,4666851⟩,
  ⟨4434905,4666453⟩,
  ⟨4434488,4666055⟩,
  ⟨4434072,4665658⟩,
  ⟨4433656,4665261⟩,
  ⟨4433241,4664864⟩,
  ⟨4432826,4664467⟩,
  ⟨4432411,4664071⟩,
  ⟨4431997,4663676⟩,
  ⟨4431583,4663280⟩,
  ⟨4431169,4662885⟩,
  ⟨4430756,4662491⟩,
  ⟨4430343,4662096⟩,
  ⟨4429931,4661702⟩,
  ⟨4429519,4661309⟩,
  ⟨4429107,4660915⟩,
  ⟨4428695,4660522⟩,
  ⟨4428284,4660130⟩,
  ⟨4427874,4659737⟩,
  ⟨4427463,4659346⟩,
  ⟨4427053,4658954⟩,
  ⟨4426643,4658563⟩,
  ⟨4426234,4658172⟩,
  ⟨4425825,4657781⟩
]

theorem screenA125000Block01024_01056 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01024 screenA125000Boundary01056 screenA125000Rows01024_01056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 1024 screenA125000Rows01024_01056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows01056_01088 : List CellEndpoint := [
  ⟨4425417,4657391⟩,
  ⟨4425008,4657001⟩,
  ⟨4424600,4656612⟩,
  ⟨4424193,4656223⟩,
  ⟨4423786,4655834⟩,
  ⟨4423379,4655445⟩,
  ⟨4422972,4655057⟩,
  ⟨4422566,4654669⟩,
  ⟨4422160,4654282⟩,
  ⟨4421755,4653894⟩,
  ⟨4421350,4653508⟩,
  ⟨4420945,4653121⟩,
  ⟨4420540,4652735⟩,
  ⟨4420136,4652349⟩,
  ⟨4419733,4651964⟩,
  ⟨4419329,4651578⟩,
  ⟨4418926,4651193⟩,
  ⟨4418523,4650809⟩,
  ⟨4418121,4650425⟩,
  ⟨4417719,4650041⟩,
  ⟨4417317,4649657⟩,
  ⟨4416916,4649274⟩,
  ⟨4416515,4648891⟩,
  ⟨4416114,4648509⟩,
  ⟨4415714,4648126⟩,
  ⟨4415314,4647745⟩,
  ⟨4414914,4647363⟩,
  ⟨4414515,4646982⟩,
  ⟨4414116,4646601⟩,
  ⟨4413717,4646220⟩,
  ⟨4413319,4645840⟩,
  ⟨4412921,4645460⟩
]

theorem screenA125000Block01056_01088 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01056 screenA125000Boundary01088 screenA125000Rows01056_01088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 1056 screenA125000Rows01056_01088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows01088_01120 : List CellEndpoint := [
  ⟨4412523,4645080⟩,
  ⟨4412126,4644701⟩,
  ⟨4411729,4644322⟩,
  ⟨4411332,4643943⟩,
  ⟨4410936,4643565⟩,
  ⟨4410540,4643187⟩,
  ⟨4410144,4642809⟩,
  ⟨4409749,4642432⟩,
  ⟨4409354,4642054⟩,
  ⟨4408959,4641678⟩,
  ⟨4408565,4641301⟩,
  ⟨4408171,4640925⟩,
  ⟨4407777,4640549⟩,
  ⟨4407384,4640174⟩,
  ⟨4406991,4639798⟩,
  ⟨4406598,4639424⟩,
  ⟨4406206,4639049⟩,
  ⟨4405813,4638675⟩,
  ⟨4405422,4638301⟩,
  ⟨4405030,4637927⟩,
  ⟨4404639,4637554⟩,
  ⟨4404248,4637181⟩,
  ⟨4403858,4636808⟩,
  ⟨4403468,4636435⟩,
  ⟨4403078,4636063⟩,
  ⟨4402688,4635691⟩,
  ⟨4402299,4635320⟩,
  ⟨4401910,4634949⟩,
  ⟨4401522,4634578⟩,
  ⟨4401133,4634207⟩,
  ⟨4400745,4633837⟩,
  ⟨4400358,4633467⟩
]

theorem screenA125000Block01088_01120 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01088 screenA125000Boundary01120 screenA125000Rows01088_01120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 1088 screenA125000Rows01088_01120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows01120_01152 : List CellEndpoint := [
  ⟨4399970,4633097⟩,
  ⟨4399583,4632728⟩,
  ⟨4399197,4632359⟩,
  ⟨4398810,4631990⟩,
  ⟨4398424,4631622⟩,
  ⟨4398039,4631253⟩,
  ⟨4397653,4630886⟩,
  ⟨4397268,4630518⟩,
  ⟨4396883,4630151⟩,
  ⟨4396499,4629784⟩,
  ⟨4396114,4629417⟩,
  ⟨4395731,4629051⟩,
  ⟨4395347,4628685⟩,
  ⟨4394964,4628319⟩,
  ⟨4394581,4627953⟩,
  ⟨4394198,4627588⟩,
  ⟨4393816,4627223⟩,
  ⟨4393434,4626859⟩,
  ⟨4393052,4626494⟩,
  ⟨4392670,4626130⟩,
  ⟨4392289,4625767⟩,
  ⟨4391909,4625403⟩,
  ⟨4391528,4625040⟩,
  ⟨4391148,4624677⟩,
  ⟨4390768,4624315⟩,
  ⟨4390388,4623952⟩,
  ⟨4390009,4623590⟩,
  ⟨4389630,4623229⟩,
  ⟨4389251,4622867⟩,
  ⟨4388873,4622506⟩,
  ⟨4388495,4622145⟩,
  ⟨4388117,4621785⟩
]

theorem screenA125000Block01120_01152 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01120 screenA125000Boundary01152 screenA125000Rows01120_01152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 1120 screenA125000Rows01120_01152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows01152_01184 : List CellEndpoint := [
  ⟨4387739,4621424⟩,
  ⟨4387362,4621065⟩,
  ⟨4386985,4620705⟩,
  ⟨4386608,4620345⟩,
  ⟨4386232,4619986⟩,
  ⟨4385856,4619628⟩,
  ⟨4385480,4619269⟩,
  ⟨4385105,4618911⟩,
  ⟨4384730,4618553⟩,
  ⟨4384355,4618195⟩,
  ⟨4383980,4617838⟩,
  ⟨4383606,4617481⟩,
  ⟨4383232,4617124⟩,
  ⟨4382858,4616767⟩,
  ⟨4382485,4616411⟩,
  ⟨4382112,4616055⟩,
  ⟨4381739,4615699⟩,
  ⟨4381367,4615344⟩,
  ⟨4380994,4614989⟩,
  ⟨4380622,4614634⟩,
  ⟨4380251,4614279⟩,
  ⟨4379879,4613925⟩,
  ⟨4379508,4613571⟩,
  ⟨4379137,4613217⟩,
  ⟨4378767,4612863⟩,
  ⟨4378397,4612510⟩,
  ⟨4378027,4612157⟩,
  ⟨4377657,4611805⟩,
  ⟨4377288,4611452⟩,
  ⟨4376919,4611100⟩,
  ⟨4376550,4610748⟩,
  ⟨4376181,4610397⟩
]

theorem screenA125000Block01152_01184 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01152 screenA125000Boundary01184 screenA125000Rows01152_01184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 1152 screenA125000Rows01152_01184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows01184_01216 : List CellEndpoint := [
  ⟨4375813,4610045⟩,
  ⟨4375445,4609694⟩,
  ⟨4375077,4609344⟩,
  ⟨4374710,4608993⟩,
  ⟨4374343,4608643⟩,
  ⟨4373976,4608293⟩,
  ⟨4373609,4607943⟩,
  ⟨4373243,4607594⟩,
  ⟨4372877,4607245⟩,
  ⟨4372511,4606896⟩,
  ⟨4372146,4606547⟩,
  ⟨4371781,4606199⟩,
  ⟨4371416,4605851⟩,
  ⟨4371051,4605503⟩,
  ⟨4370687,4605155⟩,
  ⟨4370323,4604808⟩,
  ⟨4369959,4604461⟩,
  ⟨4369596,4604114⟩,
  ⟨4369232,4603768⟩,
  ⟨4368870,4603422⟩,
  ⟨4368507,4603076⟩,
  ⟨4368144,4602730⟩,
  ⟨4367782,4602385⟩,
  ⟨4367420,4602039⟩,
  ⟨4367059,4601695⟩,
  ⟨4366698,4601350⟩,
  ⟨4366336,4601006⟩,
  ⟨4365976,4600661⟩,
  ⟨4365615,4600318⟩,
  ⟨4365255,4599974⟩,
  ⟨4364895,4599631⟩,
  ⟨4364535,4599288⟩
]

theorem screenA125000Block01184_01216 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01184 screenA125000Boundary01216 screenA125000Rows01184_01216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 1184 screenA125000Rows01184_01216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows01216_01248 : List CellEndpoint := [
  ⟨4364176,4598945⟩,
  ⟨4363817,4598602⟩,
  ⟨4363458,4598260⟩,
  ⟨4363099,4597918⟩,
  ⟨4362741,4597576⟩,
  ⟨4362383,4597235⟩,
  ⟨4362025,4596893⟩,
  ⟨4361667,4596552⟩,
  ⟨4361310,4596211⟩,
  ⟨4360953,4595871⟩,
  ⟨4360596,4595531⟩,
  ⟨4360240,4595191⟩,
  ⟨4359883,4594851⟩,
  ⟨4359528,4594511⟩,
  ⟨4359172,4594172⟩,
  ⟨4358816,4593833⟩,
  ⟨4358461,4593494⟩,
  ⟨4358106,4593156⟩,
  ⟨4357752,4592818⟩,
  ⟨4357397,4592480⟩,
  ⟨4357043,4592142⟩,
  ⟨4356689,4591805⟩,
  ⟨4356335,4591467⟩,
  ⟨4355982,4591130⟩,
  ⟨4355629,4590794⟩,
  ⟨4355276,4590457⟩,
  ⟨4354924,4590121⟩,
  ⟨4354571,4589785⟩,
  ⟨4354219,4589449⟩,
  ⟨4353867,4589114⟩,
  ⟨4353516,4588778⟩,
  ⟨4353164,4588443⟩
]

theorem screenA125000Block01216_01248 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01216 screenA125000Boundary01248 screenA125000Rows01216_01248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 1216 screenA125000Rows01216_01248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows01248_01280 : List CellEndpoint := [
  ⟨4352813,4588109⟩,
  ⟨4352463,4587774⟩,
  ⟨4352112,4587440⟩,
  ⟨4351762,4587106⟩,
  ⟨4351412,4586772⟩,
  ⟨4351062,4586439⟩,
  ⟨4350712,4586105⟩,
  ⟨4350363,4585772⟩,
  ⟨4350014,4585439⟩,
  ⟨4349665,4585107⟩,
  ⟨4349317,4584775⟩,
  ⟨4348969,4584443⟩,
  ⟨4348621,4584111⟩,
  ⟨4348273,4583779⟩,
  ⟨4347925,4583448⟩,
  ⟨4347578,4583117⟩,
  ⟨4347231,4582786⟩,
  ⟨4346884,4582455⟩,
  ⟨4346538,4582125⟩,
  ⟨4346191,4581795⟩,
  ⟨4345845,4581465⟩,
  ⟨4345500,4581135⟩,
  ⟨4345154,4580806⟩,
  ⟨4344809,4580476⟩,
  ⟨4344464,4580147⟩,
  ⟨4344119,4579819⟩,
  ⟨4343774,4579490⟩,
  ⟨4343430,4579162⟩,
  ⟨4343086,4578834⟩,
  ⟨4342742,4578506⟩,
  ⟨4342399,4578179⟩,
  ⟨4342055,4577851⟩
]

theorem screenA125000Block01248_01280 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01248 screenA125000Boundary01280 screenA125000Rows01248_01280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 1248 screenA125000Rows01248_01280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows01280_01312 : List CellEndpoint := [
  ⟨4341712,4577524⟩,
  ⟨4341369,4577197⟩,
  ⟨4341027,4576871⟩,
  ⟨4340684,4576544⟩,
  ⟨4340342,4576218⟩,
  ⟨4340000,4575892⟩,
  ⟨4339659,4575567⟩,
  ⟨4339317,4575241⟩,
  ⟨4338976,4574916⟩,
  ⟨4338635,4574591⟩,
  ⟨4338295,4574266⟩,
  ⟨4337954,4573942⟩,
  ⟨4337614,4573617⟩,
  ⟨4337274,4573293⟩,
  ⟨4336934,4572970⟩,
  ⟨4336595,4572646⟩,
  ⟨4336256,4572323⟩,
  ⟨4335917,4571999⟩,
  ⟨4335578,4571677⟩,
  ⟨4335239,4571354⟩,
  ⟨4334901,4571031⟩,
  ⟨4334563,4570709⟩,
  ⟨4334225,4570387⟩,
  ⟨4333888,4570065⟩,
  ⟨4333550,4569744⟩,
  ⟨4333213,4569422⟩,
  ⟨4332876,4569101⟩,
  ⟨4332540,4568780⟩,
  ⟨4332203,4568460⟩,
  ⟨4331867,4568139⟩,
  ⟨4331531,4567819⟩,
  ⟨4331195,4567499⟩
]

theorem screenA125000Block01280_01312 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01280 screenA125000Boundary01312 screenA125000Rows01280_01312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 1280 screenA125000Rows01280_01312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows01312_01344 : List CellEndpoint := [
  ⟨4330860,4567179⟩,
  ⟨4330525,4566860⟩,
  ⟨4330190,4566541⟩,
  ⟨4329855,4566221⟩,
  ⟨4329520,4565903⟩,
  ⟨4329186,4565584⟩,
  ⟨4328852,4565266⟩,
  ⟨4328518,4564947⟩,
  ⟨4328184,4564629⟩,
  ⟨4327851,4564312⟩,
  ⟨4327518,4563994⟩,
  ⟨4327185,4563677⟩,
  ⟨4326852,4563360⟩,
  ⟨4326520,4563043⟩,
  ⟨4326187,4562726⟩,
  ⟨4325855,4562410⟩,
  ⟨4325523,4562093⟩,
  ⟨4325192,4561777⟩,
  ⟨4324860,4561462⟩,
  ⟨4324529,4561146⟩,
  ⟨4324198,4560831⟩,
  ⟨4323868,4560515⟩,
  ⟨4323537,4560200⟩,
  ⟨4323207,4559886⟩,
  ⟨4322877,4559571⟩,
  ⟨4322547,4559257⟩,
  ⟨4322218,4558943⟩,
  ⟨4321888,4558629⟩,
  ⟨4321559,4558315⟩,
  ⟨4321230,4558002⟩,
  ⟨4320902,4557689⟩,
  ⟨4320573,4557376⟩
]

theorem screenA125000Block01312_01344 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01312 screenA125000Boundary01344 screenA125000Rows01312_01344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 1312 screenA125000Rows01312_01344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows01344_01376 : List CellEndpoint := [
  ⟨4320245,4557063⟩,
  ⟨4319917,4556750⟩,
  ⟨4319589,4556438⟩,
  ⟨4319262,4556126⟩,
  ⟨4318934,4555814⟩,
  ⟨4318607,4555502⟩,
  ⟨4318280,4555191⟩,
  ⟨4317953,4554879⟩,
  ⟨4317627,4554568⟩,
  ⟨4317301,4554257⟩,
  ⟨4316975,4553947⟩,
  ⟨4316649,4553636⟩,
  ⟨4316323,4553326⟩,
  ⟨4315998,4553016⟩,
  ⟨4315673,4552706⟩,
  ⟨4315348,4552397⟩,
  ⟨4315023,4552087⟩,
  ⟨4314698,4551778⟩,
  ⟨4314374,4551469⟩,
  ⟨4314050,4551160⟩,
  ⟨4313726,4550852⟩,
  ⟨4313403,4550543⟩,
  ⟨4313079,4550235⟩,
  ⟨4312756,4549927⟩,
  ⟨4312433,4549619⟩,
  ⟨4312110,4549312⟩,
  ⟨4311787,4549004⟩,
  ⟨4311465,4548697⟩,
  ⟨4311143,4548390⟩,
  ⟨4310821,4548084⟩,
  ⟨4310499,4547777⟩,
  ⟨4310178,4547471⟩
]

theorem screenA125000Block01344_01376 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01344 screenA125000Boundary01376 screenA125000Rows01344_01376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 1344 screenA125000Rows01344_01376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows01376_01408 : List CellEndpoint := [
  ⟨4309856,4547165⟩,
  ⟨4309535,4546859⟩,
  ⟨4309214,4546553⟩,
  ⟨4308894,4546248⟩,
  ⟨4308573,4545942⟩,
  ⟨4308253,4545637⟩,
  ⟨4307933,4545332⟩,
  ⟨4307613,4545027⟩,
  ⟨4307294,4544723⟩,
  ⟨4306974,4544419⟩,
  ⟨4306655,4544115⟩,
  ⟨4306336,4543811⟩,
  ⟨4306017,4543507⟩,
  ⟨4305699,4543203⟩,
  ⟨4305380,4542900⟩,
  ⟨4305062,4542597⟩,
  ⟨4304744,4542294⟩,
  ⟨4304426,4541992⟩,
  ⟨4304109,4541689⟩,
  ⟨4303791,4541387⟩,
  ⟨4303474,4541085⟩,
  ⟨4303157,4540783⟩,
  ⟨4302841,4540481⟩,
  ⟨4302524,4540179⟩,
  ⟨4302208,4539878⟩,
  ⟨4301892,4539577⟩,
  ⟨4301576,4539276⟩,
  ⟨4301260,4538975⟩,
  ⟨4300944,4538675⟩,
  ⟨4300629,4538375⟩,
  ⟨4300314,4538074⟩,
  ⟨4299999,4537774⟩
]

theorem screenA125000Block01376_01408 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01376 screenA125000Boundary01408 screenA125000Rows01376_01408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 1376 screenA125000Rows01376_01408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows01408_01440 : List CellEndpoint := [
  ⟨4299684,4537475⟩,
  ⟨4299370,4537175⟩,
  ⟨4299056,4536876⟩,
  ⟨4298742,4536577⟩,
  ⟨4298428,4536278⟩,
  ⟨4298114,4535979⟩,
  ⟨4297801,4535680⟩,
  ⟨4297487,4535382⟩,
  ⟨4297174,4535084⟩,
  ⟨4296861,4534786⟩,
  ⟨4296549,4534488⟩,
  ⟨4296236,4534190⟩,
  ⟨4295924,4533893⟩,
  ⟨4295612,4533596⟩,
  ⟨4295300,4533299⟩,
  ⟨4294988,4533002⟩,
  ⟨4294677,4532705⟩,
  ⟨4294365,4532408⟩,
  ⟨4294054,4532112⟩,
  ⟨4293744,4531816⟩,
  ⟨4293433,4531520⟩,
  ⟨4293122,4531224⟩,
  ⟨4292812,4530929⟩,
  ⟨4292502,4530634⟩,
  ⟨4292192,4530338⟩,
  ⟨4291882,4530044⟩,
  ⟨4291573,4529749⟩,
  ⟨4291263,4529454⟩,
  ⟨4290954,4529160⟩,
  ⟨4290645,4528866⟩,
  ⟨4290337,4528572⟩,
  ⟨4290028,4528278⟩
]

theorem screenA125000Block01408_01440 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01408 screenA125000Boundary01440 screenA125000Rows01408_01440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 1408 screenA125000Rows01408_01440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows01440_01472 : List CellEndpoint := [
  ⟨4289720,4527984⟩,
  ⟨4289412,4527691⟩,
  ⟨4289104,4527397⟩,
  ⟨4288796,4527104⟩,
  ⟨4288488,4526811⟩,
  ⟨4288181,4526519⟩,
  ⟨4287874,4526226⟩,
  ⟨4287567,4525934⟩,
  ⟨4287260,4525641⟩,
  ⟨4286953,4525350⟩,
  ⟨4286647,4525058⟩,
  ⟨4286341,4524766⟩,
  ⟨4286035,4524475⟩,
  ⟨4285729,4524183⟩,
  ⟨4285423,4523892⟩,
  ⟨4285118,4523601⟩,
  ⟨4284812,4523311⟩,
  ⟨4284507,4523020⟩,
  ⟨4284202,4522730⟩,
  ⟨4283898,4522440⟩,
  ⟨4283593,4522150⟩,
  ⟨4283289,4521860⟩,
  ⟨4282985,4521570⟩,
  ⟨4282681,4521281⟩,
  ⟨4282377,4520992⟩,
  ⟨4282073,4520703⟩,
  ⟨4281770,4520414⟩,
  ⟨4281467,4520125⟩,
  ⟨4281164,4519837⟩,
  ⟨4280861,4519548⟩,
  ⟨4280558,4519260⟩,
  ⟨4280256,4518972⟩
]

theorem screenA125000Block01440_01472 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01440 screenA125000Boundary01472 screenA125000Rows01440_01472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 1440 screenA125000Rows01440_01472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows01472_01504 : List CellEndpoint := [
  ⟨4279953,4518684⟩,
  ⟨4279651,4518397⟩,
  ⟨4279349,4518109⟩,
  ⟨4279048,4517822⟩,
  ⟨4278746,4517535⟩,
  ⟨4278445,4517248⟩,
  ⟨4278144,4516961⟩,
  ⟨4277843,4516675⟩,
  ⟨4277542,4516388⟩,
  ⟨4277241,4516102⟩,
  ⟨4276941,4515816⟩,
  ⟨4276640,4515530⟩,
  ⟨4276340,4515244⟩,
  ⟨4276041,4514959⟩,
  ⟨4275741,4514674⟩,
  ⟨4275441,4514388⟩,
  ⟨4275142,4514103⟩,
  ⟨4274843,4513819⟩,
  ⟨4274544,4513534⟩,
  ⟨4274245,4513250⟩,
  ⟨4273946,4512965⟩,
  ⟨4273648,4512681⟩,
  ⟨4273350,4512397⟩,
  ⟨4273052,4512113⟩,
  ⟨4272754,4511830⟩,
  ⟨4272456,4511546⟩,
  ⟨4272159,4511263⟩,
  ⟨4271861,4510980⟩,
  ⟨4271564,4510697⟩,
  ⟨4271267,4510415⟩,
  ⟨4270970,4510132⟩,
  ⟨4270674,4509850⟩
]

theorem screenA125000Block01472_01504 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01472 screenA125000Boundary01504 screenA125000Rows01472_01504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 1472 screenA125000Rows01472_01504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows01504_01536 : List CellEndpoint := [
  ⟨4270377,4509567⟩,
  ⟨4270081,4509285⟩,
  ⟨4269785,4509003⟩,
  ⟨4269489,4508722⟩,
  ⟨4269193,4508440⟩,
  ⟨4268898,4508159⟩,
  ⟨4268602,4507878⟩,
  ⟨4268307,4507597⟩,
  ⟨4268012,4507316⟩,
  ⟨4267717,4507035⟩,
  ⟨4267422,4506755⟩,
  ⟨4267128,4506474⟩,
  ⟨4266834,4506194⟩,
  ⟨4266539,4505914⟩,
  ⟨4266245,4505634⟩,
  ⟨4265952,4505355⟩,
  ⟨4265658,4505075⟩,
  ⟨4265364,4504796⟩,
  ⟨4265071,4504517⟩,
  ⟨4264778,4504238⟩,
  ⟨4264485,4503959⟩,
  ⟨4264192,4503680⟩,
  ⟨4263900,4503402⟩,
  ⟨4263607,4503123⟩,
  ⟨4263315,4502845⟩,
  ⟨4263023,4502567⟩,
  ⟨4262731,4502289⟩,
  ⟨4262439,4502012⟩,
  ⟨4262148,4501734⟩,
  ⟨4261857,4501457⟩,
  ⟨4261565,4501180⟩,
  ⟨4261274,4500903⟩
]

theorem screenA125000Block01504_01536 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01504 screenA125000Boundary01536 screenA125000Rows01504_01536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 1504 screenA125000Rows01504_01536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows01024_01088 : List CellEndpoint := screenA125000Rows01024_01056++screenA125000Rows01056_01088
theorem screenA125000Block01024_01088 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01024 screenA125000Boundary01088 screenA125000Rows01024_01088 :=
  screenA125000Block01024_01056.append screenA125000Block01056_01088

def screenA125000Rows01088_01152 : List CellEndpoint := screenA125000Rows01088_01120++screenA125000Rows01120_01152
theorem screenA125000Block01088_01152 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01088 screenA125000Boundary01152 screenA125000Rows01088_01152 :=
  screenA125000Block01088_01120.append screenA125000Block01120_01152

def screenA125000Rows01024_01152 : List CellEndpoint := screenA125000Rows01024_01088++screenA125000Rows01088_01152
theorem screenA125000Block01024_01152 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01024 screenA125000Boundary01152 screenA125000Rows01024_01152 :=
  screenA125000Block01024_01088.append screenA125000Block01088_01152

def screenA125000Rows01152_01216 : List CellEndpoint := screenA125000Rows01152_01184++screenA125000Rows01184_01216
theorem screenA125000Block01152_01216 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01152 screenA125000Boundary01216 screenA125000Rows01152_01216 :=
  screenA125000Block01152_01184.append screenA125000Block01184_01216

def screenA125000Rows01216_01280 : List CellEndpoint := screenA125000Rows01216_01248++screenA125000Rows01248_01280
theorem screenA125000Block01216_01280 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01216 screenA125000Boundary01280 screenA125000Rows01216_01280 :=
  screenA125000Block01216_01248.append screenA125000Block01248_01280

def screenA125000Rows01152_01280 : List CellEndpoint := screenA125000Rows01152_01216++screenA125000Rows01216_01280
theorem screenA125000Block01152_01280 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01152 screenA125000Boundary01280 screenA125000Rows01152_01280 :=
  screenA125000Block01152_01216.append screenA125000Block01216_01280

def screenA125000Rows01024_01280 : List CellEndpoint := screenA125000Rows01024_01152++screenA125000Rows01152_01280
theorem screenA125000Block01024_01280 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01024 screenA125000Boundary01280 screenA125000Rows01024_01280 :=
  screenA125000Block01024_01152.append screenA125000Block01152_01280

def screenA125000Rows01280_01344 : List CellEndpoint := screenA125000Rows01280_01312++screenA125000Rows01312_01344
theorem screenA125000Block01280_01344 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01280 screenA125000Boundary01344 screenA125000Rows01280_01344 :=
  screenA125000Block01280_01312.append screenA125000Block01312_01344

def screenA125000Rows01344_01408 : List CellEndpoint := screenA125000Rows01344_01376++screenA125000Rows01376_01408
theorem screenA125000Block01344_01408 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01344 screenA125000Boundary01408 screenA125000Rows01344_01408 :=
  screenA125000Block01344_01376.append screenA125000Block01376_01408

def screenA125000Rows01280_01408 : List CellEndpoint := screenA125000Rows01280_01344++screenA125000Rows01344_01408
theorem screenA125000Block01280_01408 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01280 screenA125000Boundary01408 screenA125000Rows01280_01408 :=
  screenA125000Block01280_01344.append screenA125000Block01344_01408

def screenA125000Rows01408_01472 : List CellEndpoint := screenA125000Rows01408_01440++screenA125000Rows01440_01472
theorem screenA125000Block01408_01472 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01408 screenA125000Boundary01472 screenA125000Rows01408_01472 :=
  screenA125000Block01408_01440.append screenA125000Block01440_01472

def screenA125000Rows01472_01536 : List CellEndpoint := screenA125000Rows01472_01504++screenA125000Rows01504_01536
theorem screenA125000Block01472_01536 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01472 screenA125000Boundary01536 screenA125000Rows01472_01536 :=
  screenA125000Block01472_01504.append screenA125000Block01504_01536

def screenA125000Rows01408_01536 : List CellEndpoint := screenA125000Rows01408_01472++screenA125000Rows01472_01536
theorem screenA125000Block01408_01536 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01408 screenA125000Boundary01536 screenA125000Rows01408_01536 :=
  screenA125000Block01408_01472.append screenA125000Block01472_01536

def screenA125000Rows01280_01536 : List CellEndpoint := screenA125000Rows01280_01408++screenA125000Rows01408_01536
theorem screenA125000Block01280_01536 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01280 screenA125000Boundary01536 screenA125000Rows01280_01536 :=
  screenA125000Block01280_01408.append screenA125000Block01408_01536

def screenA125000Rows01024_01536 : List CellEndpoint := screenA125000Rows01024_01280++screenA125000Rows01280_01536
theorem screenA125000Block01024_01536 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01024 screenA125000Boundary01536 screenA125000Rows01024_01536 :=
  screenA125000Block01024_01280.append screenA125000Block01280_01536

end V8.RealModel.ScreenGrid
