import V8Math.ScreenA101300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA101300Rows01024_01056 : List CellEndpoint := [
  ⟨4389815,4623448⟩,
  ⟨4389391,4623044⟩,
  ⟨4388967,4622639⟩,
  ⟨4388544,4622235⟩,
  ⟨4388121,4621831⟩,
  ⟨4387698,4621428⟩,
  ⟨4387276,4621025⟩,
  ⟨4386854,4620623⟩,
  ⟨4386432,4620220⟩,
  ⟨4386011,4619818⟩,
  ⟨4385590,4619417⟩,
  ⟨4385170,4619016⟩,
  ⟨4384750,4618615⟩,
  ⟨4384330,4618214⟩,
  ⟨4383911,4617814⟩,
  ⟨4383492,4617414⟩,
  ⟨4383074,4617015⟩,
  ⟨4382655,4616616⟩,
  ⟨4382237,4616217⟩,
  ⟨4381820,4615819⟩,
  ⟨4381403,4615421⟩,
  ⟨4380986,4615023⟩,
  ⟨4380570,4614626⟩,
  ⟨4380154,4614229⟩,
  ⟨4379738,4613832⟩,
  ⟨4379323,4613436⟩,
  ⟨4378908,4613040⟩,
  ⟨4378493,4612645⟩,
  ⟨4378079,4612249⟩,
  ⟨4377665,4611854⟩,
  ⟨4377252,4611460⟩,
  ⟨4376838,4611066⟩
]

theorem screenA101300Block01024_01056 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01024 screenA101300Boundary01056 screenA101300Rows01024_01056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 1024 screenA101300Rows01024_01056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows01056_01088 : List CellEndpoint := [
  ⟨4376426,4610672⟩,
  ⟨4376013,4610278⟩,
  ⟨4375601,4609885⟩,
  ⟨4375189,4609492⟩,
  ⟨4374778,4609100⟩,
  ⟨4374367,4608708⟩,
  ⟨4373956,4608316⟩,
  ⟨4373546,4607924⟩,
  ⟨4373136,4607533⟩,
  ⟨4372726,4607142⟩,
  ⟨4372317,4606752⟩,
  ⟨4371908,4606362⟩,
  ⟨4371500,4605972⟩,
  ⟨4371091,4605583⟩,
  ⟨4370683,4605193⟩,
  ⟨4370276,4604805⟩,
  ⟨4369869,4604416⟩,
  ⟨4369462,4604028⟩,
  ⟨4369055,4603640⟩,
  ⟨4368649,4603253⟩,
  ⟨4368243,4602866⟩,
  ⟨4367838,4602479⟩,
  ⟨4367433,4602092⟩,
  ⟨4367028,4601706⟩,
  ⟨4366623,4601320⟩,
  ⟨4366219,4600935⟩,
  ⟨4365816,4600550⟩,
  ⟨4365412,4600165⟩,
  ⟨4365009,4599780⟩,
  ⟨4364606,4599396⟩,
  ⟨4364204,4599012⟩,
  ⟨4363802,4598629⟩
]

theorem screenA101300Block01056_01088 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01056 screenA101300Boundary01088 screenA101300Rows01056_01088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 1056 screenA101300Rows01056_01088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows01088_01120 : List CellEndpoint := [
  ⟨4363400,4598246⟩,
  ⟨4362998,4597863⟩,
  ⟨4362597,4597480⟩,
  ⟨4362197,4597098⟩,
  ⟨4361796,4596716⟩,
  ⟨4361396,4596334⟩,
  ⟨4360996,4595953⟩,
  ⟨4360597,4595572⟩,
  ⟨4360198,4595191⟩,
  ⟨4359799,4594811⟩,
  ⟨4359401,4594431⟩,
  ⟨4359003,4594051⟩,
  ⟨4358605,4593672⟩,
  ⟨4358207,4593293⟩,
  ⟨4357810,4592914⟩,
  ⟨4357413,4592536⟩,
  ⟨4357017,4592158⟩,
  ⟨4356621,4591780⟩,
  ⟨4356225,4591402⟩,
  ⟨4355829,4591025⟩,
  ⟨4355434,4590648⟩,
  ⟨4355039,4590272⟩,
  ⟨4354645,4589895⟩,
  ⟨4354251,4589519⟩,
  ⟨4353857,4589144⟩,
  ⟨4353463,4588768⟩,
  ⟨4353070,4588393⟩,
  ⟨4352677,4588019⟩,
  ⟨4352284,4587644⟩,
  ⟨4351892,4587270⟩,
  ⟨4351500,4586896⟩,
  ⟨4351109,4586523⟩
]

theorem screenA101300Block01088_01120 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01088 screenA101300Boundary01120 screenA101300Rows01088_01120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 1088 screenA101300Rows01088_01120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows01120_01152 : List CellEndpoint := [
  ⟨4350717,4586150⟩,
  ⟨4350326,4585777⟩,
  ⟨4349936,4585404⟩,
  ⟨4349545,4585032⟩,
  ⟨4349155,4584660⟩,
  ⟨4348765,4584288⟩,
  ⟨4348376,4583917⟩,
  ⟨4347987,4583546⟩,
  ⟨4347598,4583175⟩,
  ⟨4347210,4582805⟩,
  ⟨4346821,4582435⟩,
  ⟨4346433,4582065⟩,
  ⟨4346046,4581695⟩,
  ⟨4345659,4581326⟩,
  ⟨4345272,4580957⟩,
  ⟨4344885,4580589⟩,
  ⟨4344499,4580220⟩,
  ⟨4344113,4579852⟩,
  ⟨4343727,4579484⟩,
  ⟨4343342,4579117⟩,
  ⟨4342957,4578750⟩,
  ⟨4342572,4578383⟩,
  ⟨4342187,4578016⟩,
  ⟨4341803,4577650⟩,
  ⟨4341419,4577284⟩,
  ⟨4341036,4576918⟩,
  ⟨4340652,4576553⟩,
  ⟨4340269,4576188⟩,
  ⟨4339887,4575823⟩,
  ⟨4339504,4575458⟩,
  ⟨4339122,4575094⟩,
  ⟨4338741,4574730⟩
]

theorem screenA101300Block01120_01152 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01120 screenA101300Boundary01152 screenA101300Rows01120_01152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 1120 screenA101300Rows01120_01152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows01152_01184 : List CellEndpoint := [
  ⟨4338359,4574367⟩,
  ⟨4337978,4574003⟩,
  ⟨4337597,4573640⟩,
  ⟨4337217,4573277⟩,
  ⟨4336836,4572915⟩,
  ⟨4336456,4572553⟩,
  ⟨4336077,4572191⟩,
  ⟨4335697,4571829⟩,
  ⟨4335318,4571468⟩,
  ⟨4334939,4571106⟩,
  ⟨4334561,4570746⟩,
  ⟨4334183,4570385⟩,
  ⟨4333805,4570025⟩,
  ⟨4333427,4569665⟩,
  ⟨4333050,4569305⟩,
  ⟨4332673,4568946⟩,
  ⟨4332296,4568587⟩,
  ⟨4331920,4568228⟩,
  ⟨4331544,4567870⟩,
  ⟨4331168,4567511⟩,
  ⟨4330792,4567153⟩,
  ⟨4330417,4566796⟩,
  ⟨4330042,4566438⟩,
  ⟨4329667,4566081⟩,
  ⟨4329293,4565724⟩,
  ⟨4328919,4565368⟩,
  ⟨4328545,4565011⟩,
  ⟨4328172,4564655⟩,
  ⟨4327798,4564299⟩,
  ⟨4327425,4563944⟩,
  ⟨4327053,4563589⟩,
  ⟨4326680,4563234⟩
]

theorem screenA101300Block01152_01184 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01152 screenA101300Boundary01184 screenA101300Rows01152_01184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 1152 screenA101300Rows01152_01184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows01184_01216 : List CellEndpoint := [
  ⟨4326308,4562879⟩,
  ⟨4325937,4562525⟩,
  ⟨4325565,4562171⟩,
  ⟨4325194,4561817⟩,
  ⟨4324823,4561463⟩,
  ⟨4324452,4561110⟩,
  ⟨4324082,4560757⟩,
  ⟨4323712,4560404⟩,
  ⟨4323342,4560052⟩,
  ⟨4322972,4559700⟩,
  ⟨4322603,4559348⟩,
  ⟨4322234,4558996⟩,
  ⟨4321865,4558645⟩,
  ⟨4321497,4558294⟩,
  ⟨4321129,4557943⟩,
  ⟨4320761,4557592⟩,
  ⟨4320393,4557242⟩,
  ⟨4320026,4556892⟩,
  ⟨4319659,4556542⟩,
  ⟨4319292,4556192⟩,
  ⟨4318926,4555843⟩,
  ⟨4318559,4555494⟩,
  ⟨4318193,4555145⟩,
  ⟨4317828,4554797⟩,
  ⟨4317462,4554449⟩,
  ⟨4317097,4554101⟩,
  ⟨4316732,4553753⟩,
  ⟨4316368,4553406⟩,
  ⟨4316004,4553059⟩,
  ⟨4315640,4552712⟩,
  ⟨4315276,4552365⟩,
  ⟨4314912,4552019⟩
]

theorem screenA101300Block01184_01216 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01184 screenA101300Boundary01216 screenA101300Rows01184_01216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 1184 screenA101300Rows01184_01216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows01216_01248 : List CellEndpoint := [
  ⟨4314549,4551673⟩,
  ⟨4314186,4551327⟩,
  ⟨4313824,4550981⟩,
  ⟨4313461,4550636⟩,
  ⟨4313099,4550291⟩,
  ⟨4312737,4549946⟩,
  ⟨4312376,4549602⟩,
  ⟨4312014,4549257⟩,
  ⟨4311653,4548913⟩,
  ⟨4311292,4548569⟩,
  ⟨4310932,4548226⟩,
  ⟨4310572,4547883⟩,
  ⟨4310212,4547540⟩,
  ⟨4309852,4547197⟩,
  ⟨4309492,4546854⟩,
  ⟨4309133,4546512⟩,
  ⟨4308774,4546170⟩,
  ⟨4308416,4545828⟩,
  ⟨4308057,4545487⟩,
  ⟨4307699,4545146⟩,
  ⟨4307341,4544805⟩,
  ⟨4306984,4544464⟩,
  ⟨4306626,4544124⟩,
  ⟨4306269,4543783⟩,
  ⟨4305912,4543443⟩,
  ⟨4305556,4543104⟩,
  ⟨4305199,4542764⟩,
  ⟨4304843,4542425⟩,
  ⟨4304488,4542086⟩,
  ⟨4304132,4541747⟩,
  ⟨4303777,4541409⟩,
  ⟨4303422,4541071⟩
]

theorem screenA101300Block01216_01248 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01216 screenA101300Boundary01248 screenA101300Rows01216_01248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 1216 screenA101300Rows01216_01248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows01248_01280 : List CellEndpoint := [
  ⟨4303067,4540733⟩,
  ⟨4302712,4540395⟩,
  ⟨4302358,4540058⟩,
  ⟨4302004,4539720⟩,
  ⟨4301650,4539383⟩,
  ⟨4301297,4539047⟩,
  ⟨4300944,4538710⟩,
  ⟨4300591,4538374⟩,
  ⟨4300238,4538038⟩,
  ⟨4299886,4537702⟩,
  ⟨4299533,4537367⟩,
  ⟨4299181,4537031⟩,
  ⟨4298830,4536696⟩,
  ⟨4298478,4536361⟩,
  ⟨4298127,4536027⟩,
  ⟨4297776,4535693⟩,
  ⟨4297425,4535359⟩,
  ⟨4297075,4535025⟩,
  ⟨4296725,4534691⟩,
  ⟨4296375,4534358⟩,
  ⟨4296025,4534025⟩,
  ⟨4295676,4533692⟩,
  ⟨4295327,4533359⟩,
  ⟨4294978,4533027⟩,
  ⟨4294629,4532695⟩,
  ⟨4294280,4532363⟩,
  ⟨4293932,4532031⟩,
  ⟨4293584,4531700⟩,
  ⟨4293237,4531369⟩,
  ⟨4292889,4531038⟩,
  ⟨4292542,4530707⟩,
  ⟨4292195,4530377⟩
]

theorem screenA101300Block01248_01280 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01248 screenA101300Boundary01280 screenA101300Rows01248_01280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 1248 screenA101300Rows01248_01280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows01280_01312 : List CellEndpoint := [
  ⟨4291848,4530046⟩,
  ⟨4291502,4529716⟩,
  ⟨4291156,4529387⟩,
  ⟨4290810,4529057⟩,
  ⟨4290464,4528728⟩,
  ⟨4290118,4528399⟩,
  ⟨4289773,4528070⟩,
  ⟨4289428,4527741⟩,
  ⟨4289083,4527413⟩,
  ⟨4288739,4527085⟩,
  ⟨4288394,4526757⟩,
  ⟨4288050,4526429⟩,
  ⟨4287707,4526102⟩,
  ⟨4287363,4525775⟩,
  ⟨4287020,4525448⟩,
  ⟨4286677,4525121⟩,
  ⟨4286334,4524794⟩,
  ⟨4285991,4524468⟩,
  ⟨4285649,4524142⟩,
  ⟨4285307,4523816⟩,
  ⟨4284965,4523491⟩,
  ⟨4284623,4523165⟩,
  ⟨4284282,4522840⟩,
  ⟨4283941,4522515⟩,
  ⟨4283600,4522191⟩,
  ⟨4283259,4521866⟩,
  ⟨4282918,4521542⟩,
  ⟨4282578,4521218⟩,
  ⟨4282238,4520894⟩,
  ⟨4281898,4520571⟩,
  ⟨4281559,4520247⟩,
  ⟨4281220,4519924⟩
]

theorem screenA101300Block01280_01312 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01280 screenA101300Boundary01312 screenA101300Rows01280_01312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 1280 screenA101300Rows01280_01312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows01312_01344 : List CellEndpoint := [
  ⟨4280881,4519601⟩,
  ⟨4280542,4519279⟩,
  ⟨4280203,4518956⟩,
  ⟨4279865,4518634⟩,
  ⟨4279527,4518312⟩,
  ⟨4279189,4517991⟩,
  ⟨4278851,4517669⟩,
  ⟨4278514,4517348⟩,
  ⟨4278176,4517027⟩,
  ⟨4277839,4516706⟩,
  ⟨4277503,4516385⟩,
  ⟨4277166,4516065⟩,
  ⟨4276830,4515745⟩,
  ⟨4276494,4515425⟩,
  ⟨4276158,4515105⟩,
  ⟨4275822,4514785⟩,
  ⟨4275487,4514466⟩,
  ⟨4275152,4514147⟩,
  ⟨4274817,4513828⟩,
  ⟨4274482,4513509⟩,
  ⟨4274148,4513191⟩,
  ⟨4273814,4512873⟩,
  ⟨4273480,4512555⟩,
  ⟨4273146,4512237⟩,
  ⟨4272812,4511920⟩,
  ⟨4272479,4511602⟩,
  ⟨4272146,4511285⟩,
  ⟨4271813,4510968⟩,
  ⟨4271480,4510651⟩,
  ⟨4271148,4510335⟩,
  ⟨4270816,4510019⟩,
  ⟨4270484,4509703⟩
]

theorem screenA101300Block01312_01344 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01312 screenA101300Boundary01344 screenA101300Rows01312_01344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 1312 screenA101300Rows01312_01344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows01344_01376 : List CellEndpoint := [
  ⟨4270152,4509387⟩,
  ⟨4269821,4509071⟩,
  ⟨4269489,4508756⟩,
  ⟨4269158,4508441⟩,
  ⟨4268827,4508126⟩,
  ⟨4268497,4507811⟩,
  ⟨4268166,4507496⟩,
  ⟨4267836,4507182⟩,
  ⟨4267506,4506868⟩,
  ⟨4267176,4506554⟩,
  ⟨4266847,4506240⟩,
  ⟨4266518,4505927⟩,
  ⟨4266188,4505614⟩,
  ⟨4265860,4505301⟩,
  ⟨4265531,4504988⟩,
  ⟨4265202,4504675⟩,
  ⟨4264874,4504363⟩,
  ⟨4264546,4504050⟩,
  ⟨4264218,4503738⟩,
  ⟨4263891,4503427⟩,
  ⟨4263564,4503115⟩,
  ⟨4263236,4502804⟩,
  ⟨4262910,4502492⟩,
  ⟨4262583,4502181⟩,
  ⟨4262256,4501871⟩,
  ⟨4261930,4501560⟩,
  ⟨4261604,4501250⟩,
  ⟨4261278,4500940⟩,
  ⟨4260953,4500630⟩,
  ⟨4260627,4500320⟩,
  ⟨4260302,4500010⟩,
  ⟨4259977,4499701⟩
]

theorem screenA101300Block01344_01376 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01344 screenA101300Boundary01376 screenA101300Rows01344_01376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 1344 screenA101300Rows01344_01376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows01376_01408 : List CellEndpoint := [
  ⟨4259652,4499392⟩,
  ⟨4259328,4499083⟩,
  ⟨4259003,4498774⟩,
  ⟨4258679,4498466⟩,
  ⟨4258355,4498158⟩,
  ⟨4258032,4497850⟩,
  ⟨4257708,4497542⟩,
  ⟨4257385,4497234⟩,
  ⟨4257062,4496927⟩,
  ⟨4256739,4496619⟩,
  ⟨4256416,4496312⟩,
  ⟨4256094,4496005⟩,
  ⟨4255772,4495699⟩,
  ⟨4255450,4495392⟩,
  ⟨4255128,4495086⟩,
  ⟨4254806,4494780⟩,
  ⟨4254485,4494474⟩,
  ⟨4254164,4494168⟩,
  ⟨4253843,4493863⟩,
  ⟨4253522,4493558⟩,
  ⟨4253201,4493253⟩,
  ⟨4252881,4492948⟩,
  ⟨4252561,4492643⟩,
  ⟨4252241,4492339⟩,
  ⟨4251921,4492034⟩,
  ⟨4251602,4491730⟩,
  ⟨4251282,4491426⟩,
  ⟨4250963,4491123⟩,
  ⟨4250644,4490819⟩,
  ⟨4250326,4490516⟩,
  ⟨4250007,4490213⟩,
  ⟨4249689,4489910⟩
]

theorem screenA101300Block01376_01408 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01376 screenA101300Boundary01408 screenA101300Rows01376_01408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 1376 screenA101300Rows01376_01408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows01408_01440 : List CellEndpoint := [
  ⟨4249371,4489607⟩,
  ⟨4249053,4489305⟩,
  ⟨4248735,4489002⟩,
  ⟨4248418,4488700⟩,
  ⟨4248100,4488398⟩,
  ⟨4247783,4488097⟩,
  ⟨4247466,4487795⟩,
  ⟨4247150,4487494⟩,
  ⟨4246833,4487193⟩,
  ⟨4246517,4486892⟩,
  ⟨4246201,4486591⟩,
  ⟨4245885,4486291⟩,
  ⟨4245569,4485990⟩,
  ⟨4245254,4485690⟩,
  ⟨4244939,4485390⟩,
  ⟨4244624,4485090⟩,
  ⟨4244309,4484791⟩,
  ⟨4243994,4484491⟩,
  ⟨4243680,4484192⟩,
  ⟨4243365,4483893⟩,
  ⟨4243051,4483594⟩,
  ⟨4242738,4483296⟩,
  ⟨4242424,4482997⟩,
  ⟨4242110,4482699⟩,
  ⟨4241797,4482401⟩,
  ⟨4241484,4482103⟩,
  ⟨4241171,4481805⟩,
  ⟨4240859,4481508⟩,
  ⟨4240546,4481211⟩,
  ⟨4240234,4480914⟩,
  ⟨4239922,4480617⟩,
  ⟨4239610,4480320⟩
]

theorem screenA101300Block01408_01440 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01408 screenA101300Boundary01440 screenA101300Rows01408_01440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 1408 screenA101300Rows01408_01440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows01440_01472 : List CellEndpoint := [
  ⟨4239298,4480023⟩,
  ⟨4238987,4479727⟩,
  ⟨4238675,4479431⟩,
  ⟨4238364,4479135⟩,
  ⟨4238053,4478839⟩,
  ⟨4237743,4478544⟩,
  ⟨4237432,4478248⟩,
  ⟨4237122,4477953⟩,
  ⟨4236812,4477658⟩,
  ⟨4236502,4477363⟩,
  ⟨4236192,4477068⟩,
  ⟨4235882,4476774⟩,
  ⟨4235573,4476479⟩,
  ⟨4235264,4476185⟩,
  ⟨4234955,4475891⟩,
  ⟨4234646,4475598⟩,
  ⟨4234337,4475304⟩,
  ⟨4234029,4475011⟩,
  ⟨4233721,4474718⟩,
  ⟨4233413,4474425⟩,
  ⟨4233105,4474132⟩,
  ⟨4232797,4473839⟩,
  ⟨4232490,4473547⟩,
  ⟨4232183,4473254⟩,
  ⟨4231875,4472962⟩,
  ⟨4231569,4472670⟩,
  ⟨4231262,4472379⟩,
  ⟨4230955,4472087⟩,
  ⟨4230649,4471796⟩,
  ⟨4230343,4471504⟩,
  ⟨4230037,4471213⟩,
  ⟨4229731,4470923⟩
]

theorem screenA101300Block01440_01472 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01440 screenA101300Boundary01472 screenA101300Rows01440_01472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 1440 screenA101300Rows01440_01472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows01472_01504 : List CellEndpoint := [
  ⟨4229426,4470632⟩,
  ⟨4229120,4470341⟩,
  ⟨4228815,4470051⟩,
  ⟨4228510,4469761⟩,
  ⟨4228205,4469471⟩,
  ⟨4227901,4469181⟩,
  ⟨4227596,4468892⟩,
  ⟨4227292,4468602⟩,
  ⟨4226988,4468313⟩,
  ⟨4226684,4468024⟩,
  ⟨4226380,4467735⟩,
  ⟨4226077,4467447⟩,
  ⟨4225773,4467158⟩,
  ⟨4225470,4466870⟩,
  ⟨4225167,4466582⟩,
  ⟨4224864,4466294⟩,
  ⟨4224562,4466006⟩,
  ⟨4224259,4465718⟩,
  ⟨4223957,4465431⟩,
  ⟨4223655,4465143⟩,
  ⟨4223353,4464856⟩,
  ⟨4223052,4464569⟩,
  ⟨4222750,4464283⟩,
  ⟨4222449,4463996⟩,
  ⟨4222148,4463710⟩,
  ⟨4221847,4463424⟩,
  ⟨4221546,4463137⟩,
  ⟨4221245,4462852⟩,
  ⟨4220945,4462566⟩,
  ⟨4220645,4462280⟩,
  ⟨4220345,4461995⟩,
  ⟨4220045,4461710⟩
]

theorem screenA101300Block01472_01504 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01472 screenA101300Boundary01504 screenA101300Rows01472_01504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 1472 screenA101300Rows01472_01504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows01504_01536 : List CellEndpoint := [
  ⟨4219745,4461425⟩,
  ⟨4219445,4461140⟩,
  ⟨4219146,4460855⟩,
  ⟨4218847,4460571⟩,
  ⟨4218548,4460287⟩,
  ⟨4218249,4460002⟩,
  ⟨4217951,4459718⟩,
  ⟨4217652,4459435⟩,
  ⟨4217354,4459151⟩,
  ⟨4217056,4458868⟩,
  ⟨4216758,4458584⟩,
  ⟨4216460,4458301⟩,
  ⟨4216163,4458018⟩,
  ⟨4215865,4457735⟩,
  ⟨4215568,4457453⟩,
  ⟨4215271,4457170⟩,
  ⟨4214974,4456888⟩,
  ⟨4214677,4456606⟩,
  ⟨4214381,4456324⟩,
  ⟨4214085,4456042⟩,
  ⟨4213789,4455761⟩,
  ⟨4213493,4455479⟩,
  ⟨4213197,4455198⟩,
  ⟨4212901,4454917⟩,
  ⟨4212606,4454636⟩,
  ⟨4212310,4454355⟩,
  ⟨4212015,4454075⟩,
  ⟨4211720,4453794⟩,
  ⟨4211426,4453514⟩,
  ⟨4211131,4453234⟩,
  ⟨4210837,4452954⟩,
  ⟨4210542,4452674⟩
]

theorem screenA101300Block01504_01536 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01504 screenA101300Boundary01536 screenA101300Rows01504_01536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 1504 screenA101300Rows01504_01536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows01024_01088 : List CellEndpoint := screenA101300Rows01024_01056++screenA101300Rows01056_01088
theorem screenA101300Block01024_01088 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01024 screenA101300Boundary01088 screenA101300Rows01024_01088 :=
  screenA101300Block01024_01056.append screenA101300Block01056_01088

def screenA101300Rows01088_01152 : List CellEndpoint := screenA101300Rows01088_01120++screenA101300Rows01120_01152
theorem screenA101300Block01088_01152 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01088 screenA101300Boundary01152 screenA101300Rows01088_01152 :=
  screenA101300Block01088_01120.append screenA101300Block01120_01152

def screenA101300Rows01024_01152 : List CellEndpoint := screenA101300Rows01024_01088++screenA101300Rows01088_01152
theorem screenA101300Block01024_01152 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01024 screenA101300Boundary01152 screenA101300Rows01024_01152 :=
  screenA101300Block01024_01088.append screenA101300Block01088_01152

def screenA101300Rows01152_01216 : List CellEndpoint := screenA101300Rows01152_01184++screenA101300Rows01184_01216
theorem screenA101300Block01152_01216 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01152 screenA101300Boundary01216 screenA101300Rows01152_01216 :=
  screenA101300Block01152_01184.append screenA101300Block01184_01216

def screenA101300Rows01216_01280 : List CellEndpoint := screenA101300Rows01216_01248++screenA101300Rows01248_01280
theorem screenA101300Block01216_01280 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01216 screenA101300Boundary01280 screenA101300Rows01216_01280 :=
  screenA101300Block01216_01248.append screenA101300Block01248_01280

def screenA101300Rows01152_01280 : List CellEndpoint := screenA101300Rows01152_01216++screenA101300Rows01216_01280
theorem screenA101300Block01152_01280 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01152 screenA101300Boundary01280 screenA101300Rows01152_01280 :=
  screenA101300Block01152_01216.append screenA101300Block01216_01280

def screenA101300Rows01024_01280 : List CellEndpoint := screenA101300Rows01024_01152++screenA101300Rows01152_01280
theorem screenA101300Block01024_01280 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01024 screenA101300Boundary01280 screenA101300Rows01024_01280 :=
  screenA101300Block01024_01152.append screenA101300Block01152_01280

def screenA101300Rows01280_01344 : List CellEndpoint := screenA101300Rows01280_01312++screenA101300Rows01312_01344
theorem screenA101300Block01280_01344 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01280 screenA101300Boundary01344 screenA101300Rows01280_01344 :=
  screenA101300Block01280_01312.append screenA101300Block01312_01344

def screenA101300Rows01344_01408 : List CellEndpoint := screenA101300Rows01344_01376++screenA101300Rows01376_01408
theorem screenA101300Block01344_01408 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01344 screenA101300Boundary01408 screenA101300Rows01344_01408 :=
  screenA101300Block01344_01376.append screenA101300Block01376_01408

def screenA101300Rows01280_01408 : List CellEndpoint := screenA101300Rows01280_01344++screenA101300Rows01344_01408
theorem screenA101300Block01280_01408 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01280 screenA101300Boundary01408 screenA101300Rows01280_01408 :=
  screenA101300Block01280_01344.append screenA101300Block01344_01408

def screenA101300Rows01408_01472 : List CellEndpoint := screenA101300Rows01408_01440++screenA101300Rows01440_01472
theorem screenA101300Block01408_01472 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01408 screenA101300Boundary01472 screenA101300Rows01408_01472 :=
  screenA101300Block01408_01440.append screenA101300Block01440_01472

def screenA101300Rows01472_01536 : List CellEndpoint := screenA101300Rows01472_01504++screenA101300Rows01504_01536
theorem screenA101300Block01472_01536 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01472 screenA101300Boundary01536 screenA101300Rows01472_01536 :=
  screenA101300Block01472_01504.append screenA101300Block01504_01536

def screenA101300Rows01408_01536 : List CellEndpoint := screenA101300Rows01408_01472++screenA101300Rows01472_01536
theorem screenA101300Block01408_01536 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01408 screenA101300Boundary01536 screenA101300Rows01408_01536 :=
  screenA101300Block01408_01472.append screenA101300Block01472_01536

def screenA101300Rows01280_01536 : List CellEndpoint := screenA101300Rows01280_01408++screenA101300Rows01408_01536
theorem screenA101300Block01280_01536 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01280 screenA101300Boundary01536 screenA101300Rows01280_01536 :=
  screenA101300Block01280_01408.append screenA101300Block01408_01536

def screenA101300Rows01024_01536 : List CellEndpoint := screenA101300Rows01024_01280++screenA101300Rows01280_01536
theorem screenA101300Block01024_01536 : GridCertificateBlock screenA101300Parameters screenA101300Boundary01024 screenA101300Boundary01536 screenA101300Rows01024_01536 :=
  screenA101300Block01024_01280.append screenA101300Block01280_01536

end V8.RealModel.ScreenGrid
