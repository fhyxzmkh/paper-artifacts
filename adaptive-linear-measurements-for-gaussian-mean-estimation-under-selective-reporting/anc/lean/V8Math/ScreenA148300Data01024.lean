import V8Math.ScreenA148300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA148300Rows01024_01056 : List CellEndpoint := [
  ⟨4478138,4707726⟩,
  ⟨4477722,4707328⟩,
  ⟨4477306,4706930⟩,
  ⟨4476890,4706533⟩,
  ⟨4476475,4706136⟩,
  ⟨4476060,4705739⟩,
  ⟨4475645,4705343⟩,
  ⟨4475231,4704947⟩,
  ⟨4474817,4704552⟩,
  ⟨4474404,4704156⟩,
  ⟨4473990,4703762⟩,
  ⟨4473578,4703367⟩,
  ⟨4473165,4702973⟩,
  ⟨4472753,4702579⟩,
  ⟨4472341,4702186⟩,
  ⟨4471930,4701792⟩,
  ⟨4471519,4701400⟩,
  ⟨4471109,4701007⟩,
  ⟨4470698,4700615⟩,
  ⟨4470288,4700223⟩,
  ⟨4469879,4699832⟩,
  ⟨4469470,4699441⟩,
  ⟨4469061,4699050⟩,
  ⟨4468652,4698660⟩,
  ⟨4468244,4698270⟩,
  ⟨4467837,4697880⟩,
  ⟨4467429,4697491⟩,
  ⟨4467022,4697102⟩,
  ⟨4466615,4696713⟩,
  ⟨4466209,4696325⟩,
  ⟨4465803,4695937⟩,
  ⟨4465397,4695549⟩
]

theorem screenA148300Block01024_01056 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01024 screenA148300Boundary01056 screenA148300Rows01024_01056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 1024 screenA148300Rows01024_01056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows01056_01088 : List CellEndpoint := [
  ⟨4464992,4695162⟩,
  ⟨4464587,4694775⟩,
  ⟨4464183,4694388⟩,
  ⟨4463778,4694002⟩,
  ⟨4463375,4693616⟩,
  ⟨4462971,4693230⟩,
  ⟨4462568,4692845⟩,
  ⟨4462165,4692460⟩,
  ⟨4461762,4692075⟩,
  ⟨4461360,4691691⟩,
  ⟨4460958,4691307⟩,
  ⟨4460557,4690924⟩,
  ⟨4460156,4690540⟩,
  ⟨4459755,4690157⟩,
  ⟨4459355,4689775⟩,
  ⟨4458954,4689392⟩,
  ⟨4458555,4689010⟩,
  ⟨4458155,4688629⟩,
  ⟨4457756,4688247⟩,
  ⟨4457357,4687866⟩,
  ⟨4456959,4687486⟩,
  ⟨4456561,4687105⟩,
  ⟨4456163,4686725⟩,
  ⟨4455766,4686346⟩,
  ⟨4455369,4685966⟩,
  ⟨4454972,4685587⟩,
  ⟨4454576,4685208⟩,
  ⟨4454180,4684830⟩,
  ⟨4453784,4684452⟩,
  ⟨4453388,4684074⟩,
  ⟨4452993,4683697⟩,
  ⟨4452599,4683320⟩
]

theorem screenA148300Block01056_01088 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01056 screenA148300Boundary01088 screenA148300Rows01056_01088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 1056 screenA148300Rows01056_01088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows01088_01120 : List CellEndpoint := [
  ⟨4452204,4682943⟩,
  ⟨4451810,4682566⟩,
  ⟨4451416,4682190⟩,
  ⟨4451023,4681814⟩,
  ⟨4450630,4681439⟩,
  ⟨4450237,4681063⟩,
  ⟨4449845,4680688⟩,
  ⟨4449453,4680314⟩,
  ⟨4449061,4679940⟩,
  ⟨4448669,4679566⟩,
  ⟨4448278,4679192⟩,
  ⟨4447887,4678819⟩,
  ⟨4447497,4678446⟩,
  ⟨4447107,4678073⟩,
  ⟨4446717,4677700⟩,
  ⟨4446327,4677328⟩,
  ⟨4445938,4676957⟩,
  ⟨4445549,4676585⟩,
  ⟨4445161,4676214⟩,
  ⟨4444772,4675843⟩,
  ⟨4444385,4675472⟩,
  ⟨4443997,4675102⟩,
  ⟨4443610,4674732⟩,
  ⟨4443223,4674363⟩,
  ⟨4442836,4673993⟩,
  ⟨4442450,4673624⟩,
  ⟨4442064,4673256⟩,
  ⟨4441678,4672887⟩,
  ⟨4441293,4672519⟩,
  ⟨4440908,4672151⟩,
  ⟨4440523,4671784⟩,
  ⟨4440138,4671416⟩
]

theorem screenA148300Block01088_01120 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01088 screenA148300Boundary01120 screenA148300Rows01088_01120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 1088 screenA148300Rows01088_01120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows01120_01152 : List CellEndpoint := [
  ⟨4439754,4671050⟩,
  ⟨4439370,4670683⟩,
  ⟨4438987,4670317⟩,
  ⟨4438604,4669951⟩,
  ⟨4438221,4669585⟩,
  ⟨4437838,4669220⟩,
  ⟨4437456,4668854⟩,
  ⟨4437074,4668490⟩,
  ⟨4436692,4668125⟩,
  ⟨4436311,4667761⟩,
  ⟨4435930,4667397⟩,
  ⟨4435549,4667033⟩,
  ⟨4435169,4666670⟩,
  ⟨4434789,4666307⟩,
  ⟨4434409,4665944⟩,
  ⟨4434029,4665582⟩,
  ⟨4433650,4665220⟩,
  ⟨4433271,4664858⟩,
  ⟨4432893,4664496⟩,
  ⟨4432514,4664135⟩,
  ⟨4432136,4663774⟩,
  ⟨4431759,4663413⟩,
  ⟨4431381,4663053⟩,
  ⟨4431004,4662693⟩,
  ⟨4430627,4662333⟩,
  ⟨4430251,4661973⟩,
  ⟨4429875,4661614⟩,
  ⟨4429499,4661255⟩,
  ⟨4429123,4660896⟩,
  ⟨4428748,4660538⟩,
  ⟨4428373,4660180⟩,
  ⟨4427998,4659822⟩
]

theorem screenA148300Block01120_01152 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01120 screenA148300Boundary01152 screenA148300Rows01120_01152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 1120 screenA148300Rows01120_01152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows01152_01184 : List CellEndpoint := [
  ⟨4427624,4659465⟩,
  ⟨4427250,4659107⟩,
  ⟨4426876,4658750⟩,
  ⟨4426502,4658394⟩,
  ⟨4426129,4658037⟩,
  ⟨4425756,4657681⟩,
  ⟨4425384,4657325⟩,
  ⟨4425011,4656970⟩,
  ⟨4424639,4656615⟩,
  ⟨4424267,4656260⟩,
  ⟨4423896,4655905⟩,
  ⟨4423525,4655550⟩,
  ⟨4423154,4655196⟩,
  ⟨4422783,4654842⟩,
  ⟨4422413,4654489⟩,
  ⟨4422043,4654136⟩,
  ⟨4421673,4653783⟩,
  ⟨4421304,4653430⟩,
  ⟨4420935,4653077⟩,
  ⟨4420566,4652725⟩,
  ⟨4420197,4652373⟩,
  ⟨4419829,4652022⟩,
  ⟨4419461,4651670⟩,
  ⟨4419093,4651319⟩,
  ⟨4418726,4650968⟩,
  ⟨4418359,4650618⟩,
  ⟨4417992,4650267⟩,
  ⟨4417625,4649917⟩,
  ⟨4417259,4649568⟩,
  ⟨4416893,4649218⟩,
  ⟨4416527,4648869⟩,
  ⟨4416161,4648520⟩
]

theorem screenA148300Block01152_01184 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01152 screenA148300Boundary01184 screenA148300Rows01152_01184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 1152 screenA148300Rows01152_01184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows01184_01216 : List CellEndpoint := [
  ⟨4415796,4648171⟩,
  ⟨4415431,4647823⟩,
  ⟨4415067,4647475⟩,
  ⟨4414702,4647127⟩,
  ⟨4414338,4646780⟩,
  ⟨4413975,4646432⟩,
  ⟨4413611,4646085⟩,
  ⟨4413248,4645738⟩,
  ⟨4412885,4645392⟩,
  ⟨4412522,4645046⟩,
  ⟨4412160,4644700⟩,
  ⟨4411798,4644354⟩,
  ⟨4411436,4644009⟩,
  ⟨4411074,4643663⟩,
  ⟨4410713,4643319⟩,
  ⟨4410352,4642974⟩,
  ⟨4409991,4642630⟩,
  ⟨4409631,4642285⟩,
  ⟨4409270,4641942⟩,
  ⟨4408911,4641598⟩,
  ⟨4408551,4641255⟩,
  ⟨4408191,4640912⟩,
  ⟨4407832,4640569⟩,
  ⟨4407473,4640226⟩,
  ⟨4407115,4639884⟩,
  ⟨4406757,4639542⟩,
  ⟨4406399,4639200⟩,
  ⟨4406041,4638859⟩,
  ⟨4405683,4638518⟩,
  ⟨4405326,4638177⟩,
  ⟨4404969,4637836⟩,
  ⟨4404612,4637495⟩
]

theorem screenA148300Block01184_01216 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01184 screenA148300Boundary01216 screenA148300Rows01184_01216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 1184 screenA148300Rows01184_01216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows01216_01248 : List CellEndpoint := [
  ⟨4404256,4637155⟩,
  ⟨4403900,4636815⟩,
  ⟨4403544,4636475⟩,
  ⟨4403188,4636136⟩,
  ⟨4402833,4635797⟩,
  ⟨4402478,4635458⟩,
  ⟨4402123,4635119⟩,
  ⟨4401768,4634781⟩,
  ⟨4401414,4634443⟩,
  ⟨4401060,4634105⟩,
  ⟨4400706,4633767⟩,
  ⟨4400353,4633430⟩,
  ⟨4399999,4633092⟩,
  ⟨4399646,4632756⟩,
  ⟨4399294,4632419⟩,
  ⟨4398941,4632083⟩,
  ⟨4398589,4631746⟩,
  ⟨4398237,4631410⟩,
  ⟨4397885,4631075⟩,
  ⟨4397534,4630739⟩,
  ⟨4397183,4630404⟩,
  ⟨4396832,4630069⟩,
  ⟨4396481,4629735⟩,
  ⟨4396131,4629400⟩,
  ⟨4395780,4629066⟩,
  ⟨4395431,4628732⟩,
  ⟨4395081,4628399⟩,
  ⟨4394732,4628065⟩,
  ⟨4394382,4627732⟩,
  ⟨4394034,4627399⟩,
  ⟨4393685,4627066⟩,
  ⟨4393337,4626734⟩
]

theorem screenA148300Block01216_01248 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01216 screenA148300Boundary01248 screenA148300Rows01216_01248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 1216 screenA148300Rows01216_01248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows01248_01280 : List CellEndpoint := [
  ⟨4392988,4626402⟩,
  ⟨4392641,4626070⟩,
  ⟨4392293,4625738⟩,
  ⟨4391946,4625407⟩,
  ⟨4391599,4625075⟩,
  ⟨4391252,4624744⟩,
  ⟨4390905,4624414⟩,
  ⟨4390559,4624083⟩,
  ⟨4390213,4623753⟩,
  ⟨4389867,4623423⟩,
  ⟨4389521,4623093⟩,
  ⟨4389176,4622764⟩,
  ⟨4388831,4622434⟩,
  ⟨4388486,4622105⟩,
  ⟨4388141,4621776⟩,
  ⟨4387797,4621448⟩,
  ⟨4387453,4621119⟩,
  ⟨4387109,4620791⟩,
  ⟨4386765,4620464⟩,
  ⟨4386422,4620136⟩,
  ⟨4386079,4619809⟩,
  ⟨4385736,4619481⟩,
  ⟨4385393,4619154⟩,
  ⟨4385051,4618828⟩,
  ⟨4384709,4618501⟩,
  ⟨4384367,4618175⟩,
  ⟨4384025,4617849⟩,
  ⟨4383684,4617523⟩,
  ⟨4383343,4617198⟩,
  ⟨4383002,4616873⟩,
  ⟨4382661,4616548⟩,
  ⟨4382321,4616223⟩
]

theorem screenA148300Block01248_01280 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01248 screenA148300Boundary01280 screenA148300Rows01248_01280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 1248 screenA148300Rows01248_01280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows01280_01312 : List CellEndpoint := [
  ⟨4381980,4615898⟩,
  ⟨4381641,4615574⟩,
  ⟨4381301,4615250⟩,
  ⟨4380961,4614926⟩,
  ⟨4380622,4614602⟩,
  ⟨4380283,4614279⟩,
  ⟨4379944,4613956⟩,
  ⟨4379606,4613633⟩,
  ⟨4379268,4613310⟩,
  ⟨4378930,4612988⟩,
  ⟨4378592,4612665⟩,
  ⟨4378254,4612343⟩,
  ⟨4377917,4612021⟩,
  ⟨4377580,4611700⟩,
  ⟨4377243,4611379⟩,
  ⟨4376906,4611057⟩,
  ⟨4376570,4610737⟩,
  ⟨4376234,4610416⟩,
  ⟨4375898,4610095⟩,
  ⟨4375562,4609775⟩,
  ⟨4375227,4609455⟩,
  ⟨4374892,4609135⟩,
  ⟨4374557,4608816⟩,
  ⟨4374222,4608497⟩,
  ⟨4373887,4608178⟩,
  ⟨4373553,4607859⟩,
  ⟨4373219,4607540⟩,
  ⟨4372885,4607222⟩,
  ⟨4372552,4606903⟩,
  ⟨4372218,4606585⟩,
  ⟨4371885,4606268⟩,
  ⟨4371552,4605950⟩
]

theorem screenA148300Block01280_01312 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01280 screenA148300Boundary01312 screenA148300Rows01280_01312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 1280 screenA148300Rows01280_01312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows01312_01344 : List CellEndpoint := [
  ⟨4371220,4605633⟩,
  ⟨4370887,4605316⟩,
  ⟨4370555,4604999⟩,
  ⟨4370223,4604682⟩,
  ⟨4369891,4604366⟩,
  ⟨4369560,4604050⟩,
  ⟨4369229,4603734⟩,
  ⟨4368898,4603418⟩,
  ⟨4368567,4603102⟩,
  ⟨4368236,4602787⟩,
  ⟨4367906,4602472⟩,
  ⟨4367576,4602157⟩,
  ⟨4367246,4601842⟩,
  ⟨4366916,4601528⟩,
  ⟨4366587,4601214⟩,
  ⟨4366257,4600900⟩,
  ⟨4365928,4600586⟩,
  ⟨4365600,4600272⟩,
  ⟨4365271,4599959⟩,
  ⟨4364943,4599646⟩,
  ⟨4364615,4599333⟩,
  ⟨4364287,4599020⟩,
  ⟨4363959,4598708⟩,
  ⟨4363632,4598395⟩,
  ⟨4363304,4598083⟩,
  ⟨4362977,4597772⟩,
  ⟨4362651,4597460⟩,
  ⟨4362324,4597148⟩,
  ⟨4361998,4596837⟩,
  ⟨4361672,4596526⟩,
  ⟨4361346,4596215⟩,
  ⟨4361020,4595905⟩
]

theorem screenA148300Block01312_01344 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01312 screenA148300Boundary01344 screenA148300Rows01312_01344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 1312 screenA148300Rows01312_01344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows01344_01376 : List CellEndpoint := [
  ⟨4360695,4595595⟩,
  ⟨4360369,4595284⟩,
  ⟨4360044,4594974⟩,
  ⟨4359720,4594665⟩,
  ⟨4359395,4594355⟩,
  ⟨4359071,4594046⟩,
  ⟨4358746,4593737⟩,
  ⟨4358423,4593428⟩,
  ⟨4358099,4593119⟩,
  ⟨4357775,4592811⟩,
  ⟨4357452,4592502⟩,
  ⟨4357129,4592194⟩,
  ⟨4356806,4591887⟩,
  ⟨4356484,4591579⟩,
  ⟨4356161,4591271⟩,
  ⟨4355839,4590964⟩,
  ⟨4355517,4590657⟩,
  ⟨4355195,4590350⟩,
  ⟨4354874,4590044⟩,
  ⟨4354552,4589737⟩,
  ⟨4354231,4589431⟩,
  ⟨4353910,4589125⟩,
  ⟨4353590,4588819⟩,
  ⟨4353269,4588514⟩,
  ⟨4352949,4588208⟩,
  ⟨4352629,4587903⟩,
  ⟨4352309,4587598⟩,
  ⟨4351989,4587294⟩,
  ⟨4351670,4586989⟩,
  ⟨4351351,4586685⟩,
  ⟨4351032,4586381⟩,
  ⟨4350713,4586077⟩
]

theorem screenA148300Block01344_01376 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01344 screenA148300Boundary01376 screenA148300Rows01344_01376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 1344 screenA148300Rows01344_01376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows01376_01408 : List CellEndpoint := [
  ⟨4350394,4585773⟩,
  ⟨4350076,4585469⟩,
  ⟨4349758,4585166⟩,
  ⟨4349440,4584863⟩,
  ⟨4349122,4584560⟩,
  ⟨4348805,4584257⟩,
  ⟨4348487,4583955⟩,
  ⟨4348170,4583652⟩,
  ⟨4347853,4583350⟩,
  ⟨4347537,4583048⟩,
  ⟨4347220,4582746⟩,
  ⟨4346904,4582445⟩,
  ⟨4346588,4582144⟩,
  ⟨4346272,4581842⟩,
  ⟨4345956,4581542⟩,
  ⟨4345641,4581241⟩,
  ⟨4345326,4580940⟩,
  ⟨4345011,4580640⟩,
  ⟨4344696,4580340⟩,
  ⟨4344381,4580040⟩,
  ⟨4344067,4579740⟩,
  ⟨4343752,4579440⟩,
  ⟨4343438,4579141⟩,
  ⟨4343125,4578842⟩,
  ⟨4342811,4578543⟩,
  ⟨4342498,4578244⟩,
  ⟨4342184,4577946⟩,
  ⟨4341871,4577647⟩,
  ⟨4341559,4577349⟩,
  ⟨4341246,4577051⟩,
  ⟨4340934,4576753⟩,
  ⟨4340621,4576456⟩
]

theorem screenA148300Block01376_01408 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01376 screenA148300Boundary01408 screenA148300Rows01376_01408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 1376 screenA148300Rows01376_01408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows01408_01440 : List CellEndpoint := [
  ⟨4340309,4576158⟩,
  ⟨4339998,4575861⟩,
  ⟨4339686,4575564⟩,
  ⟨4339375,4575267⟩,
  ⟨4339063,4574970⟩,
  ⟨4338752,4574674⟩,
  ⟨4338442,4574378⟩,
  ⟨4338131,4574082⟩,
  ⟨4337821,4573786⟩,
  ⟨4337510,4573490⟩,
  ⟨4337200,4573195⟩,
  ⟨4336891,4572899⟩,
  ⟨4336581,4572604⟩,
  ⟨4336272,4572309⟩,
  ⟨4335962,4572015⟩,
  ⟨4335653,4571720⟩,
  ⟨4335345,4571426⟩,
  ⟨4335036,4571132⟩,
  ⟨4334727,4570838⟩,
  ⟨4334419,4570544⟩,
  ⟨4334111,4570250⟩,
  ⟨4333803,4569957⟩,
  ⟨4333496,4569664⟩,
  ⟨4333188,4569370⟩,
  ⟨4332881,4569078⟩,
  ⟨4332574,4568785⟩,
  ⟨4332267,4568493⟩,
  ⟨4331960,4568200⟩,
  ⟨4331654,4567908⟩,
  ⟨4331348,4567616⟩,
  ⟨4331042,4567324⟩,
  ⟨4330736,4567033⟩
]

theorem screenA148300Block01408_01440 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01408 screenA148300Boundary01440 screenA148300Rows01408_01440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 1408 screenA148300Rows01408_01440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows01440_01472 : List CellEndpoint := [
  ⟨4330430,4566742⟩,
  ⟨4330125,4566450⟩,
  ⟨4329819,4566159⟩,
  ⟨4329514,4565869⟩,
  ⟨4329209,4565578⟩,
  ⟨4328904,4565288⟩,
  ⟨4328600,4564997⟩,
  ⟨4328295,4564707⟩,
  ⟨4327991,4564417⟩,
  ⟨4327687,4564128⟩,
  ⟨4327384,4563838⟩,
  ⟨4327080,4563549⟩,
  ⟨4326777,4563260⟩,
  ⟨4326473,4562971⟩,
  ⟨4326170,4562682⟩,
  ⟨4325867,4562393⟩,
  ⟨4325565,4562105⟩,
  ⟨4325262,4561817⟩,
  ⟨4324960,4561529⟩,
  ⟨4324658,4561241⟩,
  ⟨4324356,4560953⟩,
  ⟨4324054,4560666⟩,
  ⟨4323753,4560378⟩,
  ⟨4323451,4560091⟩,
  ⟨4323150,4559804⟩,
  ⟨4322849,4559517⟩,
  ⟨4322549,4559231⟩,
  ⟨4322248,4558944⟩,
  ⟨4321948,4558658⟩,
  ⟨4321647,4558372⟩,
  ⟨4321347,4558086⟩,
  ⟨4321047,4557800⟩
]

theorem screenA148300Block01440_01472 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01440 screenA148300Boundary01472 screenA148300Rows01440_01472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 1440 screenA148300Rows01440_01472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows01472_01504 : List CellEndpoint := [
  ⟨4320748,4557515⟩,
  ⟨4320448,4557229⟩,
  ⟨4320149,4556944⟩,
  ⟨4319850,4556659⟩,
  ⟨4319551,4556374⟩,
  ⟨4319252,4556090⟩,
  ⟨4318954,4555805⟩,
  ⟨4318655,4555521⟩,
  ⟨4318357,4555237⟩,
  ⟨4318059,4554953⟩,
  ⟨4317761,4554669⟩,
  ⟨4317463,4554385⟩,
  ⟨4317166,4554102⟩,
  ⟨4316869,4553819⟩,
  ⟨4316572,4553535⟩,
  ⟨4316275,4553253⟩,
  ⟨4315978,4552970⟩,
  ⟨4315681,4552687⟩,
  ⟨4315385,4552405⟩,
  ⟨4315089,4552123⟩,
  ⟨4314793,4551841⟩,
  ⟨4314497,4551559⟩,
  ⟨4314201,4551277⟩,
  ⟨4313906,4550995⟩,
  ⟨4313610,4550714⟩,
  ⟨4313315,4550433⟩,
  ⟨4313020,4550152⟩,
  ⟨4312725,4549871⟩,
  ⟨4312431,4549590⟩,
  ⟨4312136,4549310⟩,
  ⟨4311842,4549030⟩,
  ⟨4311548,4548749⟩
]

theorem screenA148300Block01472_01504 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01472 screenA148300Boundary01504 screenA148300Rows01472_01504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 1472 screenA148300Rows01472_01504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows01504_01536 : List CellEndpoint := [
  ⟨4311254,4548469⟩,
  ⟨4310961,4548190⟩,
  ⟨4310667,4547910⟩,
  ⟨4310374,4547630⟩,
  ⟨4310080,4547351⟩,
  ⟨4309787,4547072⟩,
  ⟨4309495,4546793⟩,
  ⟨4309202,4546514⟩,
  ⟨4308910,4546236⟩,
  ⟨4308617,4545957⟩,
  ⟨4308325,4545679⟩,
  ⟨4308033,4545401⟩,
  ⟨4307741,4545123⟩,
  ⟨4307450,4544845⟩,
  ⟨4307158,4544567⟩,
  ⟨4306867,4544290⟩,
  ⟨4306576,4544013⟩,
  ⟨4306285,4543736⟩,
  ⟨4305994,4543459⟩,
  ⟨4305704,4543182⟩,
  ⟨4305413,4542905⟩,
  ⟨4305123,4542629⟩,
  ⟨4304833,4542352⟩,
  ⟨4304543,4542076⟩,
  ⟨4304253,4541800⟩,
  ⟨4303964,4541525⟩,
  ⟨4303675,4541249⟩,
  ⟨4303385,4540973⟩,
  ⟨4303096,4540698⟩,
  ⟨4302808,4540423⟩,
  ⟨4302519,4540148⟩,
  ⟨4302230,4539873⟩
]

theorem screenA148300Block01504_01536 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01504 screenA148300Boundary01536 screenA148300Rows01504_01536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 1504 screenA148300Rows01504_01536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows01024_01088 : List CellEndpoint := screenA148300Rows01024_01056++screenA148300Rows01056_01088
theorem screenA148300Block01024_01088 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01024 screenA148300Boundary01088 screenA148300Rows01024_01088 :=
  screenA148300Block01024_01056.append screenA148300Block01056_01088

def screenA148300Rows01088_01152 : List CellEndpoint := screenA148300Rows01088_01120++screenA148300Rows01120_01152
theorem screenA148300Block01088_01152 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01088 screenA148300Boundary01152 screenA148300Rows01088_01152 :=
  screenA148300Block01088_01120.append screenA148300Block01120_01152

def screenA148300Rows01024_01152 : List CellEndpoint := screenA148300Rows01024_01088++screenA148300Rows01088_01152
theorem screenA148300Block01024_01152 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01024 screenA148300Boundary01152 screenA148300Rows01024_01152 :=
  screenA148300Block01024_01088.append screenA148300Block01088_01152

def screenA148300Rows01152_01216 : List CellEndpoint := screenA148300Rows01152_01184++screenA148300Rows01184_01216
theorem screenA148300Block01152_01216 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01152 screenA148300Boundary01216 screenA148300Rows01152_01216 :=
  screenA148300Block01152_01184.append screenA148300Block01184_01216

def screenA148300Rows01216_01280 : List CellEndpoint := screenA148300Rows01216_01248++screenA148300Rows01248_01280
theorem screenA148300Block01216_01280 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01216 screenA148300Boundary01280 screenA148300Rows01216_01280 :=
  screenA148300Block01216_01248.append screenA148300Block01248_01280

def screenA148300Rows01152_01280 : List CellEndpoint := screenA148300Rows01152_01216++screenA148300Rows01216_01280
theorem screenA148300Block01152_01280 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01152 screenA148300Boundary01280 screenA148300Rows01152_01280 :=
  screenA148300Block01152_01216.append screenA148300Block01216_01280

def screenA148300Rows01024_01280 : List CellEndpoint := screenA148300Rows01024_01152++screenA148300Rows01152_01280
theorem screenA148300Block01024_01280 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01024 screenA148300Boundary01280 screenA148300Rows01024_01280 :=
  screenA148300Block01024_01152.append screenA148300Block01152_01280

def screenA148300Rows01280_01344 : List CellEndpoint := screenA148300Rows01280_01312++screenA148300Rows01312_01344
theorem screenA148300Block01280_01344 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01280 screenA148300Boundary01344 screenA148300Rows01280_01344 :=
  screenA148300Block01280_01312.append screenA148300Block01312_01344

def screenA148300Rows01344_01408 : List CellEndpoint := screenA148300Rows01344_01376++screenA148300Rows01376_01408
theorem screenA148300Block01344_01408 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01344 screenA148300Boundary01408 screenA148300Rows01344_01408 :=
  screenA148300Block01344_01376.append screenA148300Block01376_01408

def screenA148300Rows01280_01408 : List CellEndpoint := screenA148300Rows01280_01344++screenA148300Rows01344_01408
theorem screenA148300Block01280_01408 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01280 screenA148300Boundary01408 screenA148300Rows01280_01408 :=
  screenA148300Block01280_01344.append screenA148300Block01344_01408

def screenA148300Rows01408_01472 : List CellEndpoint := screenA148300Rows01408_01440++screenA148300Rows01440_01472
theorem screenA148300Block01408_01472 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01408 screenA148300Boundary01472 screenA148300Rows01408_01472 :=
  screenA148300Block01408_01440.append screenA148300Block01440_01472

def screenA148300Rows01472_01536 : List CellEndpoint := screenA148300Rows01472_01504++screenA148300Rows01504_01536
theorem screenA148300Block01472_01536 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01472 screenA148300Boundary01536 screenA148300Rows01472_01536 :=
  screenA148300Block01472_01504.append screenA148300Block01504_01536

def screenA148300Rows01408_01536 : List CellEndpoint := screenA148300Rows01408_01472++screenA148300Rows01472_01536
theorem screenA148300Block01408_01536 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01408 screenA148300Boundary01536 screenA148300Rows01408_01536 :=
  screenA148300Block01408_01472.append screenA148300Block01472_01536

def screenA148300Rows01280_01536 : List CellEndpoint := screenA148300Rows01280_01408++screenA148300Rows01408_01536
theorem screenA148300Block01280_01536 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01280 screenA148300Boundary01536 screenA148300Rows01280_01536 :=
  screenA148300Block01280_01408.append screenA148300Block01408_01536

def screenA148300Rows01024_01536 : List CellEndpoint := screenA148300Rows01024_01280++screenA148300Rows01280_01536
theorem screenA148300Block01024_01536 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01024 screenA148300Boundary01536 screenA148300Rows01024_01536 :=
  screenA148300Block01024_01280.append screenA148300Block01280_01536

end V8.RealModel.ScreenGrid
