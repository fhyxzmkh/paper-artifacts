import V8Math.ScreenA121100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA121100Rows01024_01056 : List CellEndpoint := [
  ⟨4431683,4663382⟩,
  ⟨4431262,4662981⟩,
  ⟨4430842,4662579⟩,
  ⟨4430423,4662178⟩,
  ⟨4430003,4661778⟩,
  ⟨4429584,4661378⟩,
  ⟨4429166,4660978⟩,
  ⟨4428748,4660579⟩,
  ⟨4428330,4660180⟩,
  ⟨4427912,4659781⟩,
  ⟨4427495,4659382⟩,
  ⟨4427078,4658984⟩,
  ⟨4426662,4658587⟩,
  ⟨4426246,4658190⟩,
  ⟨4425830,4657793⟩,
  ⟨4425415,4657396⟩,
  ⟨4425000,4657000⟩,
  ⟨4424585,4656604⟩,
  ⟨4424171,4656208⟩,
  ⟨4423757,4655813⟩,
  ⟨4423344,4655418⟩,
  ⟨4422931,4655024⟩,
  ⟨4422518,4654630⟩,
  ⟨4422106,4654236⟩,
  ⟨4421694,4653842⟩,
  ⟨4421282,4653449⟩,
  ⟨4420871,4653056⟩,
  ⟨4420460,4652664⟩,
  ⟨4420049,4652272⟩,
  ⟨4419639,4651880⟩,
  ⟨4419229,4651489⟩,
  ⟨4418819,4651098⟩
]

theorem screenA121100Block01024_01056 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01024 screenA121100Boundary01056 screenA121100Rows01024_01056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 1024 screenA121100Rows01024_01056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows01056_01088 : List CellEndpoint := [
  ⟨4418410,4650707⟩,
  ⟨4418001,4650317⟩,
  ⟨4417593,4649927⟩,
  ⟨4417185,4649537⟩,
  ⟨4416777,4649147⟩,
  ⟨4416369,4648758⟩,
  ⟨4415962,4648370⟩,
  ⟨4415555,4647981⟩,
  ⟨4415149,4647593⟩,
  ⟨4414743,4647206⟩,
  ⟨4414337,4646818⟩,
  ⟨4413932,4646431⟩,
  ⟨4413527,4646045⟩,
  ⟨4413122,4645658⟩,
  ⟨4412718,4645272⟩,
  ⟨4412314,4644886⟩,
  ⟨4411910,4644501⟩,
  ⟨4411507,4644116⟩,
  ⟨4411104,4643731⟩,
  ⟨4410701,4643347⟩,
  ⟨4410299,4642963⟩,
  ⟨4409897,4642579⟩,
  ⟨4409496,4642196⟩,
  ⟨4409094,4641813⟩,
  ⟨4408693,4641430⟩,
  ⟨4408293,4641048⟩,
  ⟨4407892,4640665⟩,
  ⟨4407493,4640284⟩,
  ⟨4407093,4639902⟩,
  ⟨4406694,4639521⟩,
  ⟨4406295,4639140⟩,
  ⟨4405896,4638760⟩
]

theorem screenA121100Block01056_01088 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01056 screenA121100Boundary01088 screenA121100Rows01056_01088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 1056 screenA121100Rows01056_01088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows01088_01120 : List CellEndpoint := [
  ⟨4405498,4638380⟩,
  ⟨4405100,4638000⟩,
  ⟨4404703,4637620⟩,
  ⟨4404305,4637241⟩,
  ⟨4403908,4636862⟩,
  ⟨4403512,4636484⟩,
  ⟨4403116,4636105⟩,
  ⟨4402720,4635727⟩,
  ⟨4402324,4635350⟩,
  ⟨4401929,4634973⟩,
  ⟨4401534,4634596⟩,
  ⟨4401139,4634219⟩,
  ⟨4400745,4633843⟩,
  ⟨4400351,4633467⟩,
  ⟨4399957,4633091⟩,
  ⟨4399564,4632715⟩,
  ⟨4399171,4632340⟩,
  ⟨4398778,4631966⟩,
  ⟨4398386,4631591⟩,
  ⟨4397994,4631217⟩,
  ⟨4397602,4630843⟩,
  ⟨4397211,4630469⟩,
  ⟨4396820,4630096⟩,
  ⟨4396429,4629723⟩,
  ⟨4396039,4629351⟩,
  ⟨4395649,4628978⟩,
  ⟨4395259,4628606⟩,
  ⟨4394869,4628235⟩,
  ⟨4394480,4627863⟩,
  ⟨4394091,4627492⟩,
  ⟨4393703,4627121⟩,
  ⟨4393315,4626751⟩
]

theorem screenA121100Block01088_01120 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01088 screenA121100Boundary01120 screenA121100Rows01088_01120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 1088 screenA121100Rows01088_01120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows01120_01152 : List CellEndpoint := [
  ⟨4392927,4626381⟩,
  ⟨4392539,4626011⟩,
  ⟨4392152,4625641⟩,
  ⟨4391765,4625272⟩,
  ⟨4391378,4624903⟩,
  ⟨4390992,4624534⟩,
  ⟨4390606,4624166⟩,
  ⟨4390220,4623798⟩,
  ⟨4389835,4623430⟩,
  ⟨4389450,4623063⟩,
  ⟨4389065,4622696⟩,
  ⟨4388681,4622329⟩,
  ⟨4388296,4621962⟩,
  ⟨4387913,4621596⟩,
  ⟨4387529,4621230⟩,
  ⟨4387146,4620864⟩,
  ⟨4386763,4620499⟩,
  ⟨4386380,4620134⟩,
  ⟨4385998,4619769⟩,
  ⟨4385616,4619404⟩,
  ⟨4385234,4619040⟩,
  ⟨4384853,4618676⟩,
  ⟨4384472,4618313⟩,
  ⟨4384091,4617949⟩,
  ⟨4383711,4617586⟩,
  ⟨4383330,4617223⟩,
  ⟨4382951,4616861⟩,
  ⟨4382571,4616499⟩,
  ⟨4382192,4616137⟩,
  ⟨4381813,4615775⟩,
  ⟨4381434,4615414⟩,
  ⟨4381056,4615053⟩
]

theorem screenA121100Block01120_01152 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01120 screenA121100Boundary01152 screenA121100Rows01120_01152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 1120 screenA121100Rows01120_01152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows01152_01184 : List CellEndpoint := [
  ⟨4380678,4614692⟩,
  ⟨4380300,4614332⟩,
  ⟨4379922,4613972⟩,
  ⟨4379545,4613612⟩,
  ⟨4379168,4613252⟩,
  ⟨4378792,4612893⟩,
  ⟨4378415,4612534⟩,
  ⟨4378039,4612175⟩,
  ⟨4377664,4611817⟩,
  ⟨4377288,4611458⟩,
  ⟨4376913,4611101⟩,
  ⟨4376538,4610743⟩,
  ⟨4376164,4610386⟩,
  ⟨4375789,4610029⟩,
  ⟨4375416,4609672⟩,
  ⟨4375042,4609315⟩,
  ⟨4374668,4608959⟩,
  ⟨4374295,4608603⟩,
  ⟨4373923,4608248⟩,
  ⟨4373550,4607892⟩,
  ⟨4373178,4607537⟩,
  ⟨4372806,4607182⟩,
  ⟨4372434,4606828⟩,
  ⟨4372063,4606474⟩,
  ⟨4371692,4606120⟩,
  ⟨4371321,4605766⟩,
  ⟨4370951,4605413⟩,
  ⟨4370580,4605059⟩,
  ⟨4370210,4604706⟩,
  ⟨4369841,4604354⟩,
  ⟨4369471,4604002⟩,
  ⟨4369102,4603650⟩
]

theorem screenA121100Block01152_01184 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01152 screenA121100Boundary01184 screenA121100Rows01152_01184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 1152 screenA121100Rows01152_01184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows01184_01216 : List CellEndpoint := [
  ⟨4368734,4603298⟩,
  ⟨4368365,4602946⟩,
  ⟨4367997,4602595⟩,
  ⟨4367629,4602244⟩,
  ⟨4367261,4601893⟩,
  ⟨4366894,4601543⟩,
  ⟨4366527,4601193⟩,
  ⟨4366160,4600843⟩,
  ⟨4365793,4600493⟩,
  ⟨4365427,4600144⟩,
  ⟨4365061,4599795⟩,
  ⟨4364696,4599446⟩,
  ⟨4364330,4599097⟩,
  ⟨4363965,4598749⟩,
  ⟨4363600,4598401⟩,
  ⟨4363235,4598053⟩,
  ⟨4362871,4597706⟩,
  ⟨4362507,4597359⟩,
  ⟨4362143,4597012⟩,
  ⟨4361780,4596665⟩,
  ⟨4361417,4596319⟩,
  ⟨4361054,4595973⟩,
  ⟨4360691,4595627⟩,
  ⟨4360329,4595281⟩,
  ⟨4359966,4594936⟩,
  ⟨4359605,4594591⟩,
  ⟨4359243,4594246⟩,
  ⟨4358882,4593901⟩,
  ⟨4358521,4593557⟩,
  ⟨4358160,4593213⟩,
  ⟨4357799,4592869⟩,
  ⟨4357439,4592525⟩
]

theorem screenA121100Block01184_01216 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01184 screenA121100Boundary01216 screenA121100Rows01184_01216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 1184 screenA121100Rows01184_01216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows01216_01248 : List CellEndpoint := [
  ⟨4357079,4592182⟩,
  ⟨4356719,4591839⟩,
  ⟨4356360,4591496⟩,
  ⟨4356001,4591154⟩,
  ⟨4355642,4590812⟩,
  ⟨4355283,4590470⟩,
  ⟨4354925,4590128⟩,
  ⟨4354567,4589786⟩,
  ⟨4354209,4589445⟩,
  ⟨4353852,4589104⟩,
  ⟨4353494,4588763⟩,
  ⟨4353137,4588423⟩,
  ⟨4352780,4588083⟩,
  ⟨4352424,4587743⟩,
  ⟨4352068,4587403⟩,
  ⟨4351712,4587064⟩,
  ⟨4351356,4586724⟩,
  ⟨4351000,4586385⟩,
  ⟨4350645,4586047⟩,
  ⟨4350290,4585708⟩,
  ⟨4349936,4585370⟩,
  ⟨4349581,4585032⟩,
  ⟨4349227,4584695⟩,
  ⟨4348873,4584357⟩,
  ⟨4348520,4584020⟩,
  ⟨4348166,4583683⟩,
  ⟨4347813,4583346⟩,
  ⟨4347460,4583010⟩,
  ⟨4347108,4582674⟩,
  ⟨4346755,4582338⟩,
  ⟨4346403,4582002⟩,
  ⟨4346051,4581667⟩
]

theorem screenA121100Block01216_01248 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01216 screenA121100Boundary01248 screenA121100Rows01216_01248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 1216 screenA121100Rows01216_01248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows01248_01280 : List CellEndpoint := [
  ⟨4345700,4581331⟩,
  ⟨4345348,4580996⟩,
  ⟨4344997,4580662⟩,
  ⟨4344647,4580327⟩,
  ⟨4344296,4579993⟩,
  ⟨4343946,4579659⟩,
  ⟨4343596,4579325⟩,
  ⟨4343246,4578992⟩,
  ⟨4342896,4578658⟩,
  ⟨4342547,4578325⟩,
  ⟨4342198,4577993⟩,
  ⟨4341849,4577660⟩,
  ⟨4341501,4577328⟩,
  ⟨4341152,4576996⟩,
  ⟨4340804,4576664⟩,
  ⟨4340456,4576332⟩,
  ⟨4340109,4576001⟩,
  ⟨4339762,4575670⟩,
  ⟨4339415,4575339⟩,
  ⟨4339068,4575009⟩,
  ⟨4338721,4574678⟩,
  ⟨4338375,4574348⟩,
  ⟨4338029,4574018⟩,
  ⟨4337683,4573689⟩,
  ⟨4337338,4573359⟩,
  ⟨4336992,4573030⟩,
  ⟨4336647,4572701⟩,
  ⟨4336302,4572372⟩,
  ⟨4335958,4572044⟩,
  ⟨4335613,4571716⟩,
  ⟨4335269,4571388⟩,
  ⟨4334926,4571060⟩
]

theorem screenA121100Block01248_01280 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01248 screenA121100Boundary01280 screenA121100Rows01248_01280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 1248 screenA121100Rows01248_01280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows01280_01312 : List CellEndpoint := [
  ⟨4334582,4570732⟩,
  ⟨4334239,4570405⟩,
  ⟨4333895,4570078⟩,
  ⟨4333553,4569751⟩,
  ⟨4333210,4569425⟩,
  ⟨4332868,4569098⟩,
  ⟨4332525,4568772⟩,
  ⟨4332184,4568446⟩,
  ⟨4331842,4568121⟩,
  ⟨4331500,4567795⟩,
  ⟨4331159,4567470⟩,
  ⟨4330818,4567145⟩,
  ⟨4330478,4566820⟩,
  ⟨4330137,4566496⟩,
  ⟨4329797,4566171⟩,
  ⟨4329457,4565847⟩,
  ⟨4329117,4565524⟩,
  ⟨4328778,4565200⟩,
  ⟨4328438,4564877⟩,
  ⟨4328099,4564554⟩,
  ⟨4327761,4564231⟩,
  ⟨4327422,4563908⟩,
  ⟨4327084,4563585⟩,
  ⟨4326746,4563263⟩,
  ⟨4326408,4562941⟩,
  ⟨4326070,4562619⟩,
  ⟨4325733,4562298⟩,
  ⟨4325396,4561977⟩,
  ⟨4325059,4561656⟩,
  ⟨4324722,4561335⟩,
  ⟨4324385,4561014⟩,
  ⟨4324049,4560694⟩
]

theorem screenA121100Block01280_01312 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01280 screenA121100Boundary01312 screenA121100Rows01280_01312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 1280 screenA121100Rows01280_01312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows01312_01344 : List CellEndpoint := [
  ⟨4323713,4560373⟩,
  ⟨4323377,4560053⟩,
  ⟨4323042,4559734⟩,
  ⟨4322707,4559414⟩,
  ⟨4322372,4559095⟩,
  ⟨4322037,4558776⟩,
  ⟨4321702,4558457⟩,
  ⟨4321368,4558138⟩,
  ⟨4321034,4557820⟩,
  ⟨4320700,4557502⟩,
  ⟨4320366,4557184⟩,
  ⟨4320033,4556866⟩,
  ⟨4319699,4556548⟩,
  ⟨4319366,4556231⟩,
  ⟨4319034,4555914⟩,
  ⟨4318701,4555597⟩,
  ⟨4318369,4555280⟩,
  ⟨4318037,4554964⟩,
  ⟨4317705,4554648⟩,
  ⟨4317373,4554332⟩,
  ⟨4317042,4554016⟩,
  ⟨4316710,4553700⟩,
  ⟨4316380,4553385⟩,
  ⟨4316049,4553070⟩,
  ⟨4315718,4552755⟩,
  ⟨4315388,4552440⟩,
  ⟨4315058,4552126⟩,
  ⟨4314728,4551811⟩,
  ⟨4314398,4551497⟩,
  ⟨4314069,4551183⟩,
  ⟨4313740,4550870⟩,
  ⟨4313411,4550556⟩
]

theorem screenA121100Block01312_01344 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01312 screenA121100Boundary01344 screenA121100Rows01312_01344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 1312 screenA121100Rows01312_01344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows01344_01376 : List CellEndpoint := [
  ⟨4313082,4550243⟩,
  ⟨4312754,4549930⟩,
  ⟨4312425,4549617⟩,
  ⟨4312097,4549305⟩,
  ⟨4311769,4548992⟩,
  ⟨4311442,4548680⟩,
  ⟨4311114,4548368⟩,
  ⟨4310787,4548056⟩,
  ⟨4310460,4547745⟩,
  ⟨4310133,4547434⟩,
  ⟨4309807,4547123⟩,
  ⟨4309481,4546812⟩,
  ⟨4309155,4546501⟩,
  ⟨4308829,4546190⟩,
  ⟨4308503,4545880⟩,
  ⟨4308178,4545570⟩,
  ⟨4307852,4545260⟩,
  ⟨4307527,4544951⟩,
  ⟨4307203,4544641⟩,
  ⟨4306878,4544332⟩,
  ⟨4306554,4544023⟩,
  ⟨4306229,4543714⟩,
  ⟨4305905,4543406⟩,
  ⟨4305582,4543097⟩,
  ⟨4305258,4542789⟩,
  ⟨4304935,4542481⟩,
  ⟨4304612,4542173⟩,
  ⟨4304289,4541866⟩,
  ⟨4303966,4541558⟩,
  ⟨4303644,4541251⟩,
  ⟨4303322,4540944⟩,
  ⟨4303000,4540638⟩
]

theorem screenA121100Block01344_01376 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01344 screenA121100Boundary01376 screenA121100Rows01344_01376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 1344 screenA121100Rows01344_01376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows01376_01408 : List CellEndpoint := [
  ⟨4302678,4540331⟩,
  ⟨4302356,4540025⟩,
  ⟨4302035,4539718⟩,
  ⟨4301714,4539413⟩,
  ⟨4301393,4539107⟩,
  ⟨4301072,4538801⟩,
  ⟨4300752,4538496⟩,
  ⟨4300431,4538191⟩,
  ⟨4300111,4537886⟩,
  ⟨4299791,4537581⟩,
  ⟨4299471,4537277⟩,
  ⟨4299152,4536972⟩,
  ⟨4298833,4536668⟩,
  ⟨4298514,4536364⟩,
  ⟨4298195,4536061⟩,
  ⟨4297876,4535757⟩,
  ⟨4297558,4535454⟩,
  ⟨4297239,4535151⟩,
  ⟨4296921,4534848⟩,
  ⟨4296604,4534545⟩,
  ⟨4296286,4534242⟩,
  ⟨4295969,4533940⟩,
  ⟨4295651,4533638⟩,
  ⟨4295334,4533336⟩,
  ⟨4295018,4533034⟩,
  ⟨4294701,4532733⟩,
  ⟨4294385,4532431⟩,
  ⟨4294068,4532130⟩,
  ⟨4293752,4531829⟩,
  ⟨4293437,4531529⟩,
  ⟨4293121,4531228⟩,
  ⟨4292806,4530928⟩
]

theorem screenA121100Block01376_01408 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01376 screenA121100Boundary01408 screenA121100Rows01376_01408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 1376 screenA121100Rows01376_01408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows01408_01440 : List CellEndpoint := [
  ⟨4292490,4530628⟩,
  ⟨4292175,4530328⟩,
  ⟨4291861,4530028⟩,
  ⟨4291546,4529728⟩,
  ⟨4291232,4529429⟩,
  ⟨4290918,4529130⟩,
  ⟨4290604,4528831⟩,
  ⟨4290290,4528532⟩,
  ⟨4289976,4528233⟩,
  ⟨4289663,4527935⟩,
  ⟨4289350,4527637⟩,
  ⟨4289037,4527339⟩,
  ⟨4288724,4527041⟩,
  ⟨4288412,4526743⟩,
  ⟨4288099,4526446⟩,
  ⟨4287787,4526148⟩,
  ⟨4287475,4525851⟩,
  ⟨4287163,4525554⟩,
  ⟨4286852,4525258⟩,
  ⟨4286540,4524961⟩,
  ⟨4286229,4524665⟩,
  ⟨4285918,4524369⟩,
  ⟨4285607,4524073⟩,
  ⟨4285297,4523777⟩,
  ⟨4284986,4523481⟩,
  ⟨4284676,4523186⟩,
  ⟨4284366,4522891⟩,
  ⟨4284056,4522596⟩,
  ⟨4283747,4522301⟩,
  ⟨4283437,4522006⟩,
  ⟨4283128,4521712⟩,
  ⟨4282819,4521418⟩
]

theorem screenA121100Block01408_01440 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01408 screenA121100Boundary01440 screenA121100Rows01408_01440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 1408 screenA121100Rows01408_01440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows01440_01472 : List CellEndpoint := [
  ⟨4282510,4521124⟩,
  ⟨4282202,4520830⟩,
  ⟨4281893,4520536⟩,
  ⟨4281585,4520243⟩,
  ⟨4281277,4519949⟩,
  ⟨4280969,4519656⟩,
  ⟨4280661,4519363⟩,
  ⟨4280354,4519070⟩,
  ⟨4280047,4518778⟩,
  ⟨4279740,4518485⟩,
  ⟨4279433,4518193⟩,
  ⟨4279126,4517901⟩,
  ⟨4278820,4517609⟩,
  ⟨4278513,4517318⟩,
  ⟨4278207,4517026⟩,
  ⟨4277901,4516735⟩,
  ⟨4277595,4516444⟩,
  ⟨4277290,4516153⟩,
  ⟨4276984,4515862⟩,
  ⟨4276679,4515572⟩,
  ⟨4276374,4515281⟩,
  ⟨4276069,4514991⟩,
  ⟨4275765,4514701⟩,
  ⟨4275460,4514411⟩,
  ⟨4275156,4514122⟩,
  ⟨4274852,4513832⟩,
  ⟨4274548,4513543⟩,
  ⟨4274245,4513254⟩,
  ⟨4273941,4512965⟩,
  ⟨4273638,4512676⟩,
  ⟨4273335,4512387⟩,
  ⟨4273032,4512099⟩
]

theorem screenA121100Block01440_01472 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01440 screenA121100Boundary01472 screenA121100Rows01440_01472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 1440 screenA121100Rows01440_01472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows01472_01504 : List CellEndpoint := [
  ⟨4272729,4511811⟩,
  ⟨4272426,4511523⟩,
  ⟨4272124,4511235⟩,
  ⟨4271822,4510947⟩,
  ⟨4271520,4510660⟩,
  ⟨4271218,4510372⟩,
  ⟨4270916,4510085⟩,
  ⟨4270615,4509798⟩,
  ⟨4270314,4509512⟩,
  ⟨4270013,4509225⟩,
  ⟨4269712,4508939⟩,
  ⟨4269411,4508652⟩,
  ⟨4269110,4508366⟩,
  ⟨4268810,4508080⟩,
  ⟨4268510,4507795⟩,
  ⟨4268210,4507509⟩,
  ⟨4267910,4507224⟩,
  ⟨4267611,4506938⟩,
  ⟨4267311,4506653⟩,
  ⟨4267012,4506369⟩,
  ⟨4266713,4506084⟩,
  ⟨4266414,4505799⟩,
  ⟨4266115,4505515⟩,
  ⟨4265817,4505231⟩,
  ⟨4265518,4504947⟩,
  ⟨4265220,4504663⟩,
  ⟨4264922,4504379⟩,
  ⟨4264624,4504096⟩,
  ⟨4264327,4503813⟩,
  ⟨4264029,4503530⟩,
  ⟨4263732,4503247⟩,
  ⟨4263435,4502964⟩
]

theorem screenA121100Block01472_01504 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01472 screenA121100Boundary01504 screenA121100Rows01472_01504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 1472 screenA121100Rows01472_01504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows01504_01536 : List CellEndpoint := [
  ⟨4263138,4502681⟩,
  ⟨4262841,4502399⟩,
  ⟨4262545,4502116⟩,
  ⟨4262248,4501834⟩,
  ⟨4261952,4501552⟩,
  ⟨4261656,4501271⟩,
  ⟨4261360,4500989⟩,
  ⟨4261065,4500708⟩,
  ⟨4260769,4500427⟩,
  ⟨4260474,4500145⟩,
  ⟨4260179,4499865⟩,
  ⟨4259884,4499584⟩,
  ⟨4259589,4499303⟩,
  ⟨4259294,4499023⟩,
  ⟨4259000,4498743⟩,
  ⟨4258706,4498463⟩,
  ⟨4258411,4498183⟩,
  ⟨4258118,4497903⟩,
  ⟨4257824,4497623⟩,
  ⟨4257530,4497344⟩,
  ⟨4257237,4497065⟩,
  ⟨4256944,4496786⟩,
  ⟨4256651,4496507⟩,
  ⟨4256358,4496228⟩,
  ⟨4256065,4495950⟩,
  ⟨4255772,4495671⟩,
  ⟨4255480,4495393⟩,
  ⟨4255188,4495115⟩,
  ⟨4254896,4494837⟩,
  ⟨4254604,4494559⟩,
  ⟨4254312,4494282⟩,
  ⟨4254021,4494004⟩
]

theorem screenA121100Block01504_01536 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01504 screenA121100Boundary01536 screenA121100Rows01504_01536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 1504 screenA121100Rows01504_01536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows01024_01088 : List CellEndpoint := screenA121100Rows01024_01056++screenA121100Rows01056_01088
theorem screenA121100Block01024_01088 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01024 screenA121100Boundary01088 screenA121100Rows01024_01088 :=
  screenA121100Block01024_01056.append screenA121100Block01056_01088

def screenA121100Rows01088_01152 : List CellEndpoint := screenA121100Rows01088_01120++screenA121100Rows01120_01152
theorem screenA121100Block01088_01152 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01088 screenA121100Boundary01152 screenA121100Rows01088_01152 :=
  screenA121100Block01088_01120.append screenA121100Block01120_01152

def screenA121100Rows01024_01152 : List CellEndpoint := screenA121100Rows01024_01088++screenA121100Rows01088_01152
theorem screenA121100Block01024_01152 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01024 screenA121100Boundary01152 screenA121100Rows01024_01152 :=
  screenA121100Block01024_01088.append screenA121100Block01088_01152

def screenA121100Rows01152_01216 : List CellEndpoint := screenA121100Rows01152_01184++screenA121100Rows01184_01216
theorem screenA121100Block01152_01216 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01152 screenA121100Boundary01216 screenA121100Rows01152_01216 :=
  screenA121100Block01152_01184.append screenA121100Block01184_01216

def screenA121100Rows01216_01280 : List CellEndpoint := screenA121100Rows01216_01248++screenA121100Rows01248_01280
theorem screenA121100Block01216_01280 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01216 screenA121100Boundary01280 screenA121100Rows01216_01280 :=
  screenA121100Block01216_01248.append screenA121100Block01248_01280

def screenA121100Rows01152_01280 : List CellEndpoint := screenA121100Rows01152_01216++screenA121100Rows01216_01280
theorem screenA121100Block01152_01280 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01152 screenA121100Boundary01280 screenA121100Rows01152_01280 :=
  screenA121100Block01152_01216.append screenA121100Block01216_01280

def screenA121100Rows01024_01280 : List CellEndpoint := screenA121100Rows01024_01152++screenA121100Rows01152_01280
theorem screenA121100Block01024_01280 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01024 screenA121100Boundary01280 screenA121100Rows01024_01280 :=
  screenA121100Block01024_01152.append screenA121100Block01152_01280

def screenA121100Rows01280_01344 : List CellEndpoint := screenA121100Rows01280_01312++screenA121100Rows01312_01344
theorem screenA121100Block01280_01344 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01280 screenA121100Boundary01344 screenA121100Rows01280_01344 :=
  screenA121100Block01280_01312.append screenA121100Block01312_01344

def screenA121100Rows01344_01408 : List CellEndpoint := screenA121100Rows01344_01376++screenA121100Rows01376_01408
theorem screenA121100Block01344_01408 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01344 screenA121100Boundary01408 screenA121100Rows01344_01408 :=
  screenA121100Block01344_01376.append screenA121100Block01376_01408

def screenA121100Rows01280_01408 : List CellEndpoint := screenA121100Rows01280_01344++screenA121100Rows01344_01408
theorem screenA121100Block01280_01408 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01280 screenA121100Boundary01408 screenA121100Rows01280_01408 :=
  screenA121100Block01280_01344.append screenA121100Block01344_01408

def screenA121100Rows01408_01472 : List CellEndpoint := screenA121100Rows01408_01440++screenA121100Rows01440_01472
theorem screenA121100Block01408_01472 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01408 screenA121100Boundary01472 screenA121100Rows01408_01472 :=
  screenA121100Block01408_01440.append screenA121100Block01440_01472

def screenA121100Rows01472_01536 : List CellEndpoint := screenA121100Rows01472_01504++screenA121100Rows01504_01536
theorem screenA121100Block01472_01536 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01472 screenA121100Boundary01536 screenA121100Rows01472_01536 :=
  screenA121100Block01472_01504.append screenA121100Block01504_01536

def screenA121100Rows01408_01536 : List CellEndpoint := screenA121100Rows01408_01472++screenA121100Rows01472_01536
theorem screenA121100Block01408_01536 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01408 screenA121100Boundary01536 screenA121100Rows01408_01536 :=
  screenA121100Block01408_01472.append screenA121100Block01472_01536

def screenA121100Rows01280_01536 : List CellEndpoint := screenA121100Rows01280_01408++screenA121100Rows01408_01536
theorem screenA121100Block01280_01536 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01280 screenA121100Boundary01536 screenA121100Rows01280_01536 :=
  screenA121100Block01280_01408.append screenA121100Block01408_01536

def screenA121100Rows01024_01536 : List CellEndpoint := screenA121100Rows01024_01280++screenA121100Rows01280_01536
theorem screenA121100Block01024_01536 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01024 screenA121100Boundary01536 screenA121100Rows01024_01536 :=
  screenA121100Block01024_01280.append screenA121100Block01280_01536

end V8.RealModel.ScreenGrid
