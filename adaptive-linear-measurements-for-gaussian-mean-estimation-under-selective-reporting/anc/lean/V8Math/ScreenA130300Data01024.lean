import V8Math.ScreenA130300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA130300Rows01024_01056 : List CellEndpoint := [
  ⟨4447633,4678603⟩,
  ⟨4447214,4678203⟩,
  ⟨4446795,4677803⟩,
  ⟨4446377,4677403⟩,
  ⟨4445959,4677004⟩,
  ⟨4445541,4676605⟩,
  ⟨4445124,4676206⟩,
  ⟨4444707,4675808⟩,
  ⟨4444290,4675410⟩,
  ⟨4443874,4675012⟩,
  ⟨4443459,4674615⟩,
  ⟨4443043,4674219⟩,
  ⟨4442628,4673822⟩,
  ⟨4442214,4673426⟩,
  ⟨4441799,4673030⟩,
  ⟨4441385,4672635⟩,
  ⟨4440972,4672240⟩,
  ⟨4440559,4671845⟩,
  ⟨4440146,4671451⟩,
  ⟨4439733,4671057⟩,
  ⟨4439321,4670663⟩,
  ⟨4438909,4670270⟩,
  ⟨4438498,4669877⟩,
  ⟨4438087,4669484⟩,
  ⟨4437676,4669092⟩,
  ⟨4437266,4668700⟩,
  ⟨4436856,4668308⟩,
  ⟨4436446,4667917⟩,
  ⟨4436037,4667526⟩,
  ⟨4435628,4667136⟩,
  ⟨4435220,4666745⟩,
  ⟨4434811,4666355⟩
]

theorem screenA130300Block01024_01056 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01024 screenA130300Boundary01056 screenA130300Rows01024_01056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 1024 screenA130300Rows01024_01056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows01056_01088 : List CellEndpoint := [
  ⟨4434404,4665966⟩,
  ⟨4433996,4665577⟩,
  ⟨4433589,4665188⟩,
  ⟨4433182,4664799⟩,
  ⟨4432776,4664411⟩,
  ⟨4432370,4664023⟩,
  ⟨4431964,4663636⟩,
  ⟨4431558,4663249⟩,
  ⟨4431153,4662862⟩,
  ⟨4430749,4662475⟩,
  ⟨4430344,4662089⟩,
  ⟨4429940,4661703⟩,
  ⟨4429537,4661318⟩,
  ⟨4429133,4660932⟩,
  ⟨4428730,4660548⟩,
  ⟨4428328,4660163⟩,
  ⟨4427925,4659779⟩,
  ⟨4427523,4659395⟩,
  ⟨4427122,4659011⟩,
  ⟨4426720,4658628⟩,
  ⟨4426319,4658245⟩,
  ⟨4425919,4657863⟩,
  ⟨4425519,4657481⟩,
  ⟨4425119,4657099⟩,
  ⟨4424719,4656717⟩,
  ⟨4424320,4656336⟩,
  ⟨4423921,4655955⟩,
  ⟨4423522,4655574⟩,
  ⟨4423124,4655194⟩,
  ⟨4422726,4654814⟩,
  ⟨4422329,4654434⟩,
  ⟨4421931,4654055⟩
]

theorem screenA130300Block01056_01088 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01056 screenA130300Boundary01088 screenA130300Rows01056_01088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 1056 screenA130300Rows01056_01088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows01088_01120 : List CellEndpoint := [
  ⟨4421534,4653676⟩,
  ⟨4421138,4653297⟩,
  ⟨4420742,4652919⟩,
  ⟨4420346,4652541⟩,
  ⟨4419950,4652163⟩,
  ⟨4419555,4651786⟩,
  ⟨4419160,4651409⟩,
  ⟨4418765,4651032⟩,
  ⟨4418371,4650655⟩,
  ⟨4417977,4650279⟩,
  ⟨4417583,4649903⟩,
  ⟨4417190,4649528⟩,
  ⟨4416797,4649153⟩,
  ⟨4416404,4648778⟩,
  ⟨4416012,4648403⟩,
  ⟨4415620,4648029⟩,
  ⟨4415228,4647655⟩,
  ⟨4414837,4647281⟩,
  ⟨4414446,4646908⟩,
  ⟨4414055,4646535⟩,
  ⟨4413665,4646162⟩,
  ⟨4413275,4645790⟩,
  ⟨4412885,4645418⟩,
  ⟨4412496,4645046⟩,
  ⟨4412107,4644674⟩,
  ⟨4411718,4644303⟩,
  ⟨4411329,4643932⟩,
  ⟨4410941,4643562⟩,
  ⟨4410553,4643192⟩,
  ⟨4410166,4642822⟩,
  ⟨4409778,4642452⟩,
  ⟨4409392,4642083⟩
]

theorem screenA130300Block01088_01120 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01088 screenA130300Boundary01120 screenA130300Rows01088_01120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 1088 screenA130300Rows01088_01120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows01120_01152 : List CellEndpoint := [
  ⟨4409005,4641714⟩,
  ⟨4408619,4641345⟩,
  ⟨4408233,4640976⟩,
  ⟨4407847,4640608⟩,
  ⟨4407462,4640240⟩,
  ⟨4407077,4639873⟩,
  ⟨4406692,4639506⟩,
  ⟨4406308,4639139⟩,
  ⟨4405924,4638772⟩,
  ⟨4405540,4638406⟩,
  ⟨4405156,4638040⟩,
  ⟨4404773,4637674⟩,
  ⟨4404390,4637308⟩,
  ⟨4404008,4636943⟩,
  ⟨4403625,4636578⟩,
  ⟨4403243,4636214⟩,
  ⟨4402862,4635850⟩,
  ⟨4402481,4635486⟩,
  ⟨4402100,4635122⟩,
  ⟨4401719,4634758⟩,
  ⟨4401338,4634395⟩,
  ⟨4400958,4634033⟩,
  ⟨4400578,4633670⟩,
  ⟨4400199,4633308⟩,
  ⟨4399820,4632946⟩,
  ⟨4399441,4632584⟩,
  ⟨4399062,4632223⟩,
  ⟨4398684,4631862⟩,
  ⟨4398306,4631501⟩,
  ⟨4397928,4631141⟩,
  ⟨4397551,4630780⟩,
  ⟨4397174,4630420⟩
]

theorem screenA130300Block01120_01152 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01120 screenA130300Boundary01152 screenA130300Rows01120_01152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 1120 screenA130300Rows01120_01152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows01152_01184 : List CellEndpoint := [
  ⟨4396797,4630061⟩,
  ⟨4396420,4629701⟩,
  ⟨4396044,4629342⟩,
  ⟨4395668,4628984⟩,
  ⟨4395293,4628625⟩,
  ⟨4394917,4628267⟩,
  ⟨4394542,4627909⟩,
  ⟨4394168,4627551⟩,
  ⟨4393793,4627194⟩,
  ⟨4393419,4626837⟩,
  ⟨4393045,4626480⟩,
  ⟨4392671,4626124⟩,
  ⟨4392298,4625767⟩,
  ⟨4391925,4625412⟩,
  ⟨4391553,4625056⟩,
  ⟨4391180,4624700⟩,
  ⟨4390808,4624345⟩,
  ⟨4390436,4623991⟩,
  ⟨4390065,4623636⟩,
  ⟨4389693,4623282⟩,
  ⟨4389322,4622928⟩,
  ⟨4388952,4622574⟩,
  ⟨4388581,4622221⟩,
  ⟨4388211,4621867⟩,
  ⟨4387841,4621515⟩,
  ⟨4387472,4621162⟩,
  ⟨4387103,4620810⟩,
  ⟨4386734,4620458⟩,
  ⟨4386365,4620106⟩,
  ⟨4385997,4619754⟩,
  ⟨4385629,4619403⟩,
  ⟨4385261,4619052⟩
]

theorem screenA130300Block01152_01184 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01152 screenA130300Boundary01184 screenA130300Rows01152_01184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 1152 screenA130300Rows01152_01184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows01184_01216 : List CellEndpoint := [
  ⟨4384893,4618701⟩,
  ⟨4384526,4618351⟩,
  ⟨4384159,4618001⟩,
  ⟨4383792,4617651⟩,
  ⟨4383426,4617301⟩,
  ⟨4383060,4616952⟩,
  ⟨4382694,4616603⟩,
  ⟨4382328,4616254⟩,
  ⟨4381963,4615905⟩,
  ⟨4381598,4615557⟩,
  ⟨4381233,4615209⟩,
  ⟨4380869,4614861⟩,
  ⟨4380504,4614514⟩,
  ⟨4380141,4614167⟩,
  ⟨4379777,4613820⟩,
  ⟨4379414,4613473⟩,
  ⟨4379050,4613127⟩,
  ⟨4378688,4612781⟩,
  ⟨4378325,4612435⟩,
  ⟨4377963,4612089⟩,
  ⟨4377601,4611744⟩,
  ⟨4377239,4611399⟩,
  ⟨4376878,4611054⟩,
  ⟨4376517,4610709⟩,
  ⟨4376156,4610365⟩,
  ⟨4375795,4610021⟩,
  ⟨4375435,4609677⟩,
  ⟨4375075,4609334⟩,
  ⟨4374715,4608990⟩,
  ⟨4374355,4608647⟩,
  ⟨4373996,4608305⟩,
  ⟨4373637,4607962⟩
]

theorem screenA130300Block01184_01216 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01184 screenA130300Boundary01216 screenA130300Rows01184_01216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 1184 screenA130300Rows01184_01216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows01216_01248 : List CellEndpoint := [
  ⟨4373278,4607620⟩,
  ⟨4372920,4607278⟩,
  ⟨4372561,4606936⟩,
  ⟨4372204,4606595⟩,
  ⟨4371846,4606254⟩,
  ⟨4371488,4605913⟩,
  ⟨4371131,4605572⟩,
  ⟨4370774,4605232⟩,
  ⟨4370418,4604891⟩,
  ⟨4370061,4604551⟩,
  ⟨4369705,4604212⟩,
  ⟨4369350,4603872⟩,
  ⟨4368994,4603533⟩,
  ⟨4368639,4603194⟩,
  ⟨4368284,4602856⟩,
  ⟨4367929,4602517⟩,
  ⟨4367574,4602179⟩,
  ⟨4367220,4601841⟩,
  ⟨4366866,4601504⟩,
  ⟨4366512,4601166⟩,
  ⟨4366159,4600829⟩,
  ⟨4365806,4600492⟩,
  ⟨4365453,4600156⟩,
  ⟨4365100,4599819⟩,
  ⟨4364748,4599483⟩,
  ⟨4364395,4599147⟩,
  ⟨4364044,4598811⟩,
  ⟨4363692,4598476⟩,
  ⟨4363340,4598141⟩,
  ⟨4362989,4597806⟩,
  ⟨4362638,4597471⟩,
  ⟨4362288,4597137⟩
]

theorem screenA130300Block01216_01248 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01216 screenA130300Boundary01248 screenA130300Rows01216_01248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 1216 screenA130300Rows01216_01248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows01248_01280 : List CellEndpoint := [
  ⟨4361937,4596803⟩,
  ⟨4361587,4596469⟩,
  ⟨4361237,4596135⟩,
  ⟨4360888,4595802⟩,
  ⟨4360538,4595469⟩,
  ⟨4360189,4595136⟩,
  ⟨4359840,4594803⟩,
  ⟨4359492,4594470⟩,
  ⟨4359143,4594138⟩,
  ⟨4358795,4593806⟩,
  ⟨4358447,4593474⟩,
  ⟨4358100,4593143⟩,
  ⟨4357753,4592812⟩,
  ⟨4357405,4592481⟩,
  ⟨4357059,4592150⟩,
  ⟨4356712,4591819⟩,
  ⟨4356366,4591489⟩,
  ⟨4356020,4591159⟩,
  ⟨4355674,4590829⟩,
  ⟨4355328,4590500⟩,
  ⟨4354983,4590170⟩,
  ⟨4354638,4589841⟩,
  ⟨4354293,4589512⟩,
  ⟨4353948,4589184⟩,
  ⟨4353604,4588855⟩,
  ⟨4353260,4588527⟩,
  ⟨4352916,4588199⟩,
  ⟨4352572,4587872⟩,
  ⟨4352229,4587544⟩,
  ⟨4351885,4587217⟩,
  ⟨4351543,4586890⟩,
  ⟨4351200,4586563⟩
]

theorem screenA130300Block01248_01280 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01248 screenA130300Boundary01280 screenA130300Rows01248_01280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 1248 screenA130300Rows01248_01280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows01280_01312 : List CellEndpoint := [
  ⟨4350858,4586237⟩,
  ⟨4350515,4585911⟩,
  ⟨4350173,4585584⟩,
  ⟨4349832,4585259⟩,
  ⟨4349490,4584933⟩,
  ⟨4349149,4584608⟩,
  ⟨4348808,4584283⟩,
  ⟨4348467,4583958⟩,
  ⟨4348127,4583633⟩,
  ⟨4347787,4583309⟩,
  ⟨4347447,4582985⟩,
  ⟨4347107,4582661⟩,
  ⟨4346767,4582337⟩,
  ⟨4346428,4582013⟩,
  ⟨4346089,4581690⟩,
  ⟨4345750,4581367⟩,
  ⟨4345411,4581044⟩,
  ⟨4345073,4580722⟩,
  ⟨4344735,4580399⟩,
  ⟨4344397,4580077⟩,
  ⟨4344060,4579755⟩,
  ⟨4343722,4579434⟩,
  ⟨4343385,4579112⟩,
  ⟨4343048,4578791⟩,
  ⟨4342711,4578470⟩,
  ⟨4342375,4578149⟩,
  ⟨4342039,4577829⟩,
  ⟨4341703,4577508⟩,
  ⟨4341367,4577188⟩,
  ⟨4341031,4576868⟩,
  ⟨4340696,4576549⟩,
  ⟨4340361,4576229⟩
]

theorem screenA130300Block01280_01312 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01280 screenA130300Boundary01312 screenA130300Rows01280_01312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 1280 screenA130300Rows01280_01312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows01312_01344 : List CellEndpoint := [
  ⟨4340026,4575910⟩,
  ⟨4339691,4575591⟩,
  ⟨4339357,4575272⟩,
  ⟨4339023,4574954⟩,
  ⟨4338689,4574636⟩,
  ⟨4338355,4574317⟩,
  ⟨4338022,4574000⟩,
  ⟨4337689,4573682⟩,
  ⟨4337356,4573365⟩,
  ⟨4337023,4573047⟩,
  ⟨4336690,4572730⟩,
  ⟨4336358,4572414⟩,
  ⟨4336026,4572097⟩,
  ⟨4335694,4571781⟩,
  ⟨4335363,4571465⟩,
  ⟨4335031,4571149⟩,
  ⟨4334700,4570833⟩,
  ⟨4334369,4570518⟩,
  ⟨4334038,4570202⟩,
  ⟨4333708,4569887⟩,
  ⟨4333377,4569572⟩,
  ⟨4333047,4569258⟩,
  ⟨4332718,4568943⟩,
  ⟨4332388,4568629⟩,
  ⟨4332059,4568315⟩,
  ⟨4331729,4568002⟩,
  ⟨4331401,4567688⟩,
  ⟨4331072,4567375⟩,
  ⟨4330743,4567062⟩,
  ⟨4330415,4566749⟩,
  ⟨4330087,4566436⟩,
  ⟨4329759,4566124⟩
]

theorem screenA130300Block01312_01344 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01312 screenA130300Boundary01344 screenA130300Rows01312_01344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 1312 screenA130300Rows01312_01344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows01344_01376 : List CellEndpoint := [
  ⟨4329432,4565812⟩,
  ⟨4329104,4565500⟩,
  ⟨4328777,4565188⟩,
  ⟨4328450,4564876⟩,
  ⟨4328123,4564565⟩,
  ⟨4327797,4564254⟩,
  ⟨4327471,4563943⟩,
  ⟨4327145,4563632⟩,
  ⟨4326819,4563321⟩,
  ⟨4326493,4563011⟩,
  ⟨4326168,4562701⟩,
  ⟨4325843,4562391⟩,
  ⟨4325518,4562081⟩,
  ⟨4325193,4561772⟩,
  ⟨4324868,4561462⟩,
  ⟨4324544,4561153⟩,
  ⟨4324220,4560845⟩,
  ⟨4323896,4560536⟩,
  ⟨4323572,4560227⟩,
  ⟨4323249,4559919⟩,
  ⟨4322926,4559611⟩,
  ⟨4322603,4559303⟩,
  ⟨4322280,4558996⟩,
  ⟨4321957,4558688⟩,
  ⟨4321635,4558381⟩,
  ⟨4321313,4558074⟩,
  ⟨4320991,4557767⟩,
  ⟨4320669,4557461⟩,
  ⟨4320347,4557154⟩,
  ⟨4320026,4556848⟩,
  ⟨4319705,4556542⟩,
  ⟨4319384,4556236⟩
]

theorem screenA130300Block01344_01376 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01344 screenA130300Boundary01376 screenA130300Rows01344_01376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 1344 screenA130300Rows01344_01376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows01376_01408 : List CellEndpoint := [
  ⟨4319063,4555931⟩,
  ⟨4318743,4555625⟩,
  ⟨4318423,4555320⟩,
  ⟨4318103,4555015⟩,
  ⟨4317783,4554710⟩,
  ⟨4317463,4554406⟩,
  ⟨4317144,4554101⟩,
  ⟨4316824,4553797⟩,
  ⟨4316505,4553493⟩,
  ⟨4316187,4553190⟩,
  ⟨4315868,4552886⟩,
  ⟨4315550,4552583⟩,
  ⟨4315232,4552280⟩,
  ⟨4314914,4551977⟩,
  ⟨4314596,4551674⟩,
  ⟨4314278,4551371⟩,
  ⟨4313961,4551069⟩,
  ⟨4313644,4550767⟩,
  ⟨4313327,4550465⟩,
  ⟨4313010,4550163⟩,
  ⟨4312694,4549861⟩,
  ⟨4312377,4549560⟩,
  ⟨4312061,4549259⟩,
  ⟨4311745,4548958⟩,
  ⟨4311430,4548657⟩,
  ⟨4311114,4548357⟩,
  ⟨4310799,4548056⟩,
  ⟨4310484,4547756⟩,
  ⟨4310169,4547456⟩,
  ⟨4309854,4547156⟩,
  ⟨4309540,4546857⟩,
  ⟨4309225,4546557⟩
]

theorem screenA130300Block01376_01408 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01376 screenA130300Boundary01408 screenA130300Rows01376_01408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 1376 screenA130300Rows01376_01408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows01408_01440 : List CellEndpoint := [
  ⟨4308911,4546258⟩,
  ⟨4308597,4545959⟩,
  ⟨4308284,4545660⟩,
  ⟨4307970,4545361⟩,
  ⟨4307657,4545063⟩,
  ⟨4307344,4544765⟩,
  ⟨4307031,4544467⟩,
  ⟨4306718,4544169⟩,
  ⟨4306406,4543871⟩,
  ⟨4306094,4543574⟩,
  ⟨4305782,4543276⟩,
  ⟨4305470,4542979⟩,
  ⟨4305158,4542682⟩,
  ⟨4304847,4542386⟩,
  ⟨4304535,4542089⟩,
  ⟨4304224,4541793⟩,
  ⟨4303913,4541497⟩,
  ⟨4303603,4541201⟩,
  ⟨4303292,4540905⟩,
  ⟨4302982,4540609⟩,
  ⟨4302672,4540314⟩,
  ⟨4302362,4540019⟩,
  ⟨4302052,4539724⟩,
  ⟨4301743,4539429⟩,
  ⟨4301433,4539134⟩,
  ⟨4301124,4538840⟩,
  ⟨4300815,4538546⟩,
  ⟨4300507,4538252⟩,
  ⟨4300198,4537958⟩,
  ⟨4299890,4537664⟩,
  ⟨4299582,4537371⟩,
  ⟨4299274,4537077⟩
]

theorem screenA130300Block01408_01440 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01408 screenA130300Boundary01440 screenA130300Rows01408_01440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 1408 screenA130300Rows01408_01440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows01440_01472 : List CellEndpoint := [
  ⟨4298966,4536784⟩,
  ⟨4298658,4536491⟩,
  ⟨4298351,4536198⟩,
  ⟨4298044,4535906⟩,
  ⟨4297737,4535614⟩,
  ⟨4297430,4535321⟩,
  ⟨4297124,4535029⟩,
  ⟨4296817,4534737⟩,
  ⟨4296511,4534446⟩,
  ⟨4296205,4534154⟩,
  ⟨4295899,4533863⟩,
  ⟨4295594,4533572⟩,
  ⟨4295288,4533281⟩,
  ⟨4294983,4532990⟩,
  ⟨4294678,4532700⟩,
  ⟨4294373,4532409⟩,
  ⟨4294068,4532119⟩,
  ⟨4293764,4531829⟩,
  ⟨4293459,4531539⟩,
  ⟨4293155,4531250⟩,
  ⟨4292851,4530960⟩,
  ⟨4292548,4530671⟩,
  ⟨4292244,4530382⟩,
  ⟨4291941,4530093⟩,
  ⟨4291638,4529804⟩,
  ⟨4291335,4529516⟩,
  ⟨4291032,4529227⟩,
  ⟨4290729,4528939⟩,
  ⟨4290427,4528651⟩,
  ⟨4290124,4528363⟩,
  ⟨4289822,4528076⟩,
  ⟨4289521,4527788⟩
]

theorem screenA130300Block01440_01472 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01440 screenA130300Boundary01472 screenA130300Rows01440_01472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 1440 screenA130300Rows01440_01472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows01472_01504 : List CellEndpoint := [
  ⟨4289219,4527501⟩,
  ⟨4288917,4527214⟩,
  ⟨4288616,4526927⟩,
  ⟨4288315,4526640⟩,
  ⟨4288014,4526354⟩,
  ⟨4287713,4526067⟩,
  ⟨4287413,4525781⟩,
  ⟨4287112,4525495⟩,
  ⟨4286812,4525209⟩,
  ⟨4286512,4524923⟩,
  ⟨4286212,4524638⟩,
  ⟨4285913,4524352⟩,
  ⟨4285613,4524067⟩,
  ⟨4285314,4523782⟩,
  ⟨4285015,4523498⟩,
  ⟨4284716,4523213⟩,
  ⟨4284417,4522928⟩,
  ⟨4284118,4522644⟩,
  ⟨4283820,4522360⟩,
  ⟨4283522,4522076⟩,
  ⟨4283224,4521792⟩,
  ⟨4282926,4521509⟩,
  ⟨4282628,4521225⟩,
  ⟨4282331,4520942⟩,
  ⟨4282034,4520659⟩,
  ⟨4281736,4520376⟩,
  ⟨4281439,4520093⟩,
  ⟨4281143,4519811⟩,
  ⟨4280846,4519528⟩,
  ⟨4280550,4519246⟩,
  ⟨4280254,4518964⟩,
  ⟨4279957,4518682⟩
]

theorem screenA130300Block01472_01504 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01472 screenA130300Boundary01504 screenA130300Rows01472_01504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 1472 screenA130300Rows01472_01504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows01504_01536 : List CellEndpoint := [
  ⟨4279662,4518401⟩,
  ⟨4279366,4518119⟩,
  ⟨4279070,4517838⟩,
  ⟨4278775,4517556⟩,
  ⟨4278480,4517275⟩,
  ⟨4278185,4516995⟩,
  ⟨4277890,4516714⟩,
  ⟨4277595,4516433⟩,
  ⟨4277301,4516153⟩,
  ⟨4277007,4515873⟩,
  ⟨4276713,4515593⟩,
  ⟨4276419,4515313⟩,
  ⟨4276125,4515033⟩,
  ⟨4275831,4514754⟩,
  ⟨4275538,4514475⟩,
  ⟨4275245,4514195⟩,
  ⟨4274952,4513916⟩,
  ⟨4274659,4513638⟩,
  ⟨4274366,4513359⟩,
  ⟨4274074,4513080⟩,
  ⟨4273781,4512802⟩,
  ⟨4273489,4512524⟩,
  ⟨4273197,4512246⟩,
  ⟨4272905,4511968⟩,
  ⟨4272614,4511691⟩,
  ⟨4272322,4511413⟩,
  ⟨4272031,4511136⟩,
  ⟨4271740,4510859⟩,
  ⟨4271449,4510582⟩,
  ⟨4271158,4510305⟩,
  ⟨4270867,4510028⟩,
  ⟨4270577,4509752⟩
]

theorem screenA130300Block01504_01536 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01504 screenA130300Boundary01536 screenA130300Rows01504_01536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 1504 screenA130300Rows01504_01536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows01024_01088 : List CellEndpoint := screenA130300Rows01024_01056++screenA130300Rows01056_01088
theorem screenA130300Block01024_01088 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01024 screenA130300Boundary01088 screenA130300Rows01024_01088 :=
  screenA130300Block01024_01056.append screenA130300Block01056_01088

def screenA130300Rows01088_01152 : List CellEndpoint := screenA130300Rows01088_01120++screenA130300Rows01120_01152
theorem screenA130300Block01088_01152 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01088 screenA130300Boundary01152 screenA130300Rows01088_01152 :=
  screenA130300Block01088_01120.append screenA130300Block01120_01152

def screenA130300Rows01024_01152 : List CellEndpoint := screenA130300Rows01024_01088++screenA130300Rows01088_01152
theorem screenA130300Block01024_01152 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01024 screenA130300Boundary01152 screenA130300Rows01024_01152 :=
  screenA130300Block01024_01088.append screenA130300Block01088_01152

def screenA130300Rows01152_01216 : List CellEndpoint := screenA130300Rows01152_01184++screenA130300Rows01184_01216
theorem screenA130300Block01152_01216 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01152 screenA130300Boundary01216 screenA130300Rows01152_01216 :=
  screenA130300Block01152_01184.append screenA130300Block01184_01216

def screenA130300Rows01216_01280 : List CellEndpoint := screenA130300Rows01216_01248++screenA130300Rows01248_01280
theorem screenA130300Block01216_01280 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01216 screenA130300Boundary01280 screenA130300Rows01216_01280 :=
  screenA130300Block01216_01248.append screenA130300Block01248_01280

def screenA130300Rows01152_01280 : List CellEndpoint := screenA130300Rows01152_01216++screenA130300Rows01216_01280
theorem screenA130300Block01152_01280 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01152 screenA130300Boundary01280 screenA130300Rows01152_01280 :=
  screenA130300Block01152_01216.append screenA130300Block01216_01280

def screenA130300Rows01024_01280 : List CellEndpoint := screenA130300Rows01024_01152++screenA130300Rows01152_01280
theorem screenA130300Block01024_01280 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01024 screenA130300Boundary01280 screenA130300Rows01024_01280 :=
  screenA130300Block01024_01152.append screenA130300Block01152_01280

def screenA130300Rows01280_01344 : List CellEndpoint := screenA130300Rows01280_01312++screenA130300Rows01312_01344
theorem screenA130300Block01280_01344 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01280 screenA130300Boundary01344 screenA130300Rows01280_01344 :=
  screenA130300Block01280_01312.append screenA130300Block01312_01344

def screenA130300Rows01344_01408 : List CellEndpoint := screenA130300Rows01344_01376++screenA130300Rows01376_01408
theorem screenA130300Block01344_01408 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01344 screenA130300Boundary01408 screenA130300Rows01344_01408 :=
  screenA130300Block01344_01376.append screenA130300Block01376_01408

def screenA130300Rows01280_01408 : List CellEndpoint := screenA130300Rows01280_01344++screenA130300Rows01344_01408
theorem screenA130300Block01280_01408 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01280 screenA130300Boundary01408 screenA130300Rows01280_01408 :=
  screenA130300Block01280_01344.append screenA130300Block01344_01408

def screenA130300Rows01408_01472 : List CellEndpoint := screenA130300Rows01408_01440++screenA130300Rows01440_01472
theorem screenA130300Block01408_01472 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01408 screenA130300Boundary01472 screenA130300Rows01408_01472 :=
  screenA130300Block01408_01440.append screenA130300Block01440_01472

def screenA130300Rows01472_01536 : List CellEndpoint := screenA130300Rows01472_01504++screenA130300Rows01504_01536
theorem screenA130300Block01472_01536 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01472 screenA130300Boundary01536 screenA130300Rows01472_01536 :=
  screenA130300Block01472_01504.append screenA130300Block01504_01536

def screenA130300Rows01408_01536 : List CellEndpoint := screenA130300Rows01408_01472++screenA130300Rows01472_01536
theorem screenA130300Block01408_01536 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01408 screenA130300Boundary01536 screenA130300Rows01408_01536 :=
  screenA130300Block01408_01472.append screenA130300Block01472_01536

def screenA130300Rows01280_01536 : List CellEndpoint := screenA130300Rows01280_01408++screenA130300Rows01408_01536
theorem screenA130300Block01280_01536 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01280 screenA130300Boundary01536 screenA130300Rows01280_01536 :=
  screenA130300Block01280_01408.append screenA130300Block01408_01536

def screenA130300Rows01024_01536 : List CellEndpoint := screenA130300Rows01024_01280++screenA130300Rows01280_01536
theorem screenA130300Block01024_01536 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01024 screenA130300Boundary01536 screenA130300Rows01024_01536 :=
  screenA130300Block01024_01280.append screenA130300Block01280_01536

end V8.RealModel.ScreenGrid
