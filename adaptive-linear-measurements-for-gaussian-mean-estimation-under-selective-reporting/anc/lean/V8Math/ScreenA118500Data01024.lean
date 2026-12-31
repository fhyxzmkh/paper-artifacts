import V8Math.ScreenA118500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA118500Rows01024_01056 : List CellEndpoint := [
  ⟨4424451,4656482⟩,
  ⟨4424030,4656080⟩,
  ⟨4423609,4655678⟩,
  ⟨4423189,4655277⟩,
  ⟨4422769,4654876⟩,
  ⟨4422349,4654475⟩,
  ⟨4421930,4654075⟩,
  ⟨4421511,4653675⟩,
  ⟨4421093,4653275⟩,
  ⟨4420674,4652876⟩,
  ⟨4420257,4652477⟩,
  ⟨4419839,4652078⟩,
  ⟨4419422,4651680⟩,
  ⟨4419006,4651282⟩,
  ⟨4418589,4650885⟩,
  ⟨4418173,4650488⟩,
  ⟨4417758,4650091⟩,
  ⟨4417343,4649694⟩,
  ⟨4416928,4649298⟩,
  ⟨4416513,4648903⟩,
  ⟨4416099,4648507⟩,
  ⟨4415686,4648112⟩,
  ⟨4415272,4647717⟩,
  ⟨4414859,4647323⟩,
  ⟨4414446,4646929⟩,
  ⟨4414034,4646535⟩,
  ⟨4413622,4646142⟩,
  ⟨4413211,4645749⟩,
  ⟨4412799,4645356⟩,
  ⟨4412388,4644964⟩,
  ⟨4411978,4644572⟩,
  ⟨4411568,4644181⟩
]

theorem screenA118500Block01024_01056 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01024 screenA118500Boundary01056 screenA118500Rows01024_01056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 1024 screenA118500Rows01024_01056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows01056_01088 : List CellEndpoint := [
  ⟨4411158,4643789⟩,
  ⟨4410748,4643398⟩,
  ⟨4410339,4643008⟩,
  ⟨4409931,4642618⟩,
  ⟨4409522,4642228⟩,
  ⟨4409114,4641838⟩,
  ⟨4408706,4641449⟩,
  ⟨4408299,4641060⟩,
  ⟨4407892,4640671⟩,
  ⟨4407485,4640283⟩,
  ⟨4407079,4639895⟩,
  ⟨4406673,4639508⟩,
  ⟨4406267,4639121⟩,
  ⟨4405862,4638734⟩,
  ⟨4405457,4638347⟩,
  ⟨4405053,4637961⟩,
  ⟨4404648,4637575⟩,
  ⟨4404244,4637189⟩,
  ⟨4403841,4636804⟩,
  ⟨4403438,4636419⟩,
  ⟨4403035,4636035⟩,
  ⟨4402632,4635650⟩,
  ⟨4402230,4635266⟩,
  ⟨4401828,4634883⟩,
  ⟨4401427,4634500⟩,
  ⟨4401025,4634117⟩,
  ⟨4400624,4633734⟩,
  ⟨4400224,4633352⟩,
  ⟨4399824,4632970⟩,
  ⟨4399424,4632588⟩,
  ⟨4399024,4632207⟩,
  ⟨4398625,4631826⟩
]

theorem screenA118500Block01056_01088 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01056 screenA118500Boundary01088 screenA118500Rows01056_01088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 1056 screenA118500Rows01056_01088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows01088_01120 : List CellEndpoint := [
  ⟨4398226,4631445⟩,
  ⟨4397828,4631065⟩,
  ⟨4397430,4630685⟩,
  ⟨4397032,4630305⟩,
  ⟨4396634,4629926⟩,
  ⟨4396237,4629546⟩,
  ⟨4395840,4629168⟩,
  ⟨4395444,4628789⟩,
  ⟨4395048,4628411⟩,
  ⟨4394652,4628033⟩,
  ⟨4394256,4627656⟩,
  ⟨4393861,4627279⟩,
  ⟨4393466,4626902⟩,
  ⟨4393071,4626525⟩,
  ⟨4392677,4626149⟩,
  ⟨4392283,4625773⟩,
  ⟨4391890,4625397⟩,
  ⟨4391496,4625022⟩,
  ⟨4391104,4624647⟩,
  ⟨4390711,4624272⟩,
  ⟨4390319,4623898⟩,
  ⟨4389927,4623524⟩,
  ⟨4389535,4623150⟩,
  ⟨4389144,4622777⟩,
  ⟨4388753,4622404⟩,
  ⟨4388362,4622031⟩,
  ⟨4387972,4621658⟩,
  ⟨4387582,4621286⟩,
  ⟨4387192,4620914⟩,
  ⟨4386802,4620542⟩,
  ⟨4386413,4620171⟩,
  ⟨4386024,4619800⟩
]

theorem screenA118500Block01088_01120 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01088 screenA118500Boundary01120 screenA118500Rows01088_01120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 1088 screenA118500Rows01088_01120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows01120_01152 : List CellEndpoint := [
  ⟨4385636,4619429⟩,
  ⟨4385248,4619059⟩,
  ⟨4384860,4618689⟩,
  ⟨4384472,4618319⟩,
  ⟨4384085,4617950⟩,
  ⟨4383698,4617581⟩,
  ⟨4383312,4617212⟩,
  ⟨4382925,4616843⟩,
  ⟨4382539,4616475⟩,
  ⟨4382154,4616107⟩,
  ⟨4381768,4615739⟩,
  ⟨4381383,4615372⟩,
  ⟨4380999,4615005⟩,
  ⟨4380614,4614638⟩,
  ⟨4380230,4614271⟩,
  ⟨4379846,4613905⟩,
  ⟨4379463,4613539⟩,
  ⟨4379080,4613174⟩,
  ⟨4378697,4612808⟩,
  ⟨4378314,4612443⟩,
  ⟨4377932,4612079⟩,
  ⟨4377550,4611714⟩,
  ⟨4377168,4611350⟩,
  ⟨4376787,4610986⟩,
  ⟨4376406,4610623⟩,
  ⟨4376025,4610259⟩,
  ⟨4375645,4609896⟩,
  ⟨4375264,4609534⟩,
  ⟨4374885,4609171⟩,
  ⟨4374505,4608809⟩,
  ⟨4374126,4608447⟩,
  ⟨4373747,4608086⟩
]

theorem screenA118500Block01120_01152 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01120 screenA118500Boundary01152 screenA118500Rows01120_01152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 1120 screenA118500Rows01120_01152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows01152_01184 : List CellEndpoint := [
  ⟨4373368,4607725⟩,
  ⟨4372990,4607364⟩,
  ⟨4372612,4607003⟩,
  ⟨4372234,4606643⟩,
  ⟨4371856,4606283⟩,
  ⟨4371479,4605923⟩,
  ⟨4371102,4605563⟩,
  ⟨4370726,4605204⟩,
  ⟨4370350,4604845⟩,
  ⟨4369974,4604486⟩,
  ⟨4369598,4604128⟩,
  ⟨4369222,4603770⟩,
  ⟨4368847,4603412⟩,
  ⟨4368473,4603055⟩,
  ⟨4368098,4602697⟩,
  ⟨4367724,4602340⟩,
  ⟨4367350,4601984⟩,
  ⟨4366976,4601627⟩,
  ⟨4366603,4601271⟩,
  ⟨4366230,4600915⟩,
  ⟨4365857,4600560⟩,
  ⟨4365484,4600204⟩,
  ⟨4365112,4599849⟩,
  ⟨4364740,4599495⟩,
  ⟨4364369,4599140⟩,
  ⟨4363997,4598786⟩,
  ⟨4363626,4598432⟩,
  ⟨4363255,4598078⟩,
  ⟨4362885,4597725⟩,
  ⟨4362515,4597372⟩,
  ⟨4362145,4597019⟩,
  ⟨4361775,4596667⟩
]

theorem screenA118500Block01152_01184 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01152 screenA118500Boundary01184 screenA118500Rows01152_01184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 1152 screenA118500Rows01152_01184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows01184_01216 : List CellEndpoint := [
  ⟨4361406,4596314⟩,
  ⟨4361037,4595962⟩,
  ⟨4360668,4595611⟩,
  ⟨4360300,4595259⟩,
  ⟨4359931,4594908⟩,
  ⟨4359563,4594557⟩,
  ⟨4359196,4594206⟩,
  ⟨4358828,4593856⟩,
  ⟨4358461,4593506⟩,
  ⟨4358094,4593156⟩,
  ⟨4357728,4592806⟩,
  ⟨4357362,4592457⟩,
  ⟨4356996,4592108⟩,
  ⟨4356630,4591759⟩,
  ⟨4356264,4591411⟩,
  ⟨4355899,4591063⟩,
  ⟨4355534,4590715⟩,
  ⟨4355170,4590367⟩,
  ⟨4354805,4590020⟩,
  ⟨4354441,4589672⟩,
  ⟨4354078,4589325⟩,
  ⟨4353714,4588979⟩,
  ⟨4353351,4588632⟩,
  ⟨4352988,4588286⟩,
  ⟨4352625,4587940⟩,
  ⟨4352263,4587595⟩,
  ⟨4351901,4587250⟩,
  ⟨4351539,4586904⟩,
  ⟨4351177,4586560⟩,
  ⟨4350816,4586215⟩,
  ⟨4350455,4585871⟩,
  ⟨4350094,4585527⟩
]

theorem screenA118500Block01184_01216 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01184 screenA118500Boundary01216 screenA118500Rows01184_01216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 1184 screenA118500Rows01184_01216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows01216_01248 : List CellEndpoint := [
  ⟨4349733,4585183⟩,
  ⟨4349373,4584840⟩,
  ⟨4349013,4584496⟩,
  ⟨4348654,4584153⟩,
  ⟨4348294,4583811⟩,
  ⟨4347935,4583468⟩,
  ⟨4347576,4583126⟩,
  ⟨4347217,4582784⟩,
  ⟨4346859,4582442⟩,
  ⟨4346501,4582101⟩,
  ⟨4346143,4581760⟩,
  ⟨4345785,4581419⟩,
  ⟨4345428,4581078⟩,
  ⟨4345071,4580737⟩,
  ⟨4344714,4580397⟩,
  ⟨4344358,4580057⟩,
  ⟨4344001,4579718⟩,
  ⟨4343645,4579378⟩,
  ⟨4343290,4579039⟩,
  ⟨4342934,4578700⟩,
  ⟨4342579,4578362⟩,
  ⟨4342224,4578023⟩,
  ⟨4341869,4577685⟩,
  ⟨4341515,4577347⟩,
  ⟨4341161,4577009⟩,
  ⟨4340807,4576672⟩,
  ⟨4340453,4576335⟩,
  ⟨4340100,4575998⟩,
  ⟨4339746,4575661⟩,
  ⟨4339394,4575325⟩,
  ⟨4339041,4574989⟩,
  ⟨4338689,4574653⟩
]

theorem screenA118500Block01216_01248 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01216 screenA118500Boundary01248 screenA118500Rows01216_01248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 1216 screenA118500Rows01216_01248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows01248_01280 : List CellEndpoint := [
  ⟨4338336,4574317⟩,
  ⟨4337985,4573982⟩,
  ⟨4337633,4573646⟩,
  ⟨4337282,4573311⟩,
  ⟨4336930,4572977⟩,
  ⟨4336580,4572642⟩,
  ⟨4336229,4572308⟩,
  ⟨4335879,4571974⟩,
  ⟨4335529,4571640⟩,
  ⟨4335179,4571307⟩,
  ⟨4334829,4570974⟩,
  ⟨4334480,4570641⟩,
  ⟨4334131,4570308⟩,
  ⟨4333782,4569975⟩,
  ⟨4333433,4569643⟩,
  ⟨4333085,4569311⟩,
  ⟨4332737,4568979⟩,
  ⟨4332389,4568648⟩,
  ⟨4332041,4568316⟩,
  ⟨4331694,4567985⟩,
  ⟨4331347,4567654⟩,
  ⟨4331000,4567324⟩,
  ⟨4330654,4566994⟩,
  ⟨4330307,4566663⟩,
  ⟨4329961,4566334⟩,
  ⟨4329615,4566004⟩,
  ⟨4329270,4565675⟩,
  ⟨4328924,4565345⟩,
  ⟨4328579,4565016⟩,
  ⟨4328234,4564688⟩,
  ⟨4327890,4564359⟩,
  ⟨4327545,4564031⟩
]

theorem screenA118500Block01248_01280 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01248 screenA118500Boundary01280 screenA118500Rows01248_01280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 1248 screenA118500Rows01248_01280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows01280_01312 : List CellEndpoint := [
  ⟨4327201,4563703⟩,
  ⟨4326857,4563375⟩,
  ⟨4326514,4563048⟩,
  ⟨4326170,4562720⟩,
  ⟨4325827,4562393⟩,
  ⟨4325484,4562067⟩,
  ⟨4325142,4561740⟩,
  ⟨4324799,4561414⟩,
  ⟨4324457,4561088⟩,
  ⟨4324115,4560762⟩,
  ⟨4323773,4560436⟩,
  ⟨4323432,4560111⟩,
  ⟨4323091,4559785⟩,
  ⟨4322750,4559460⟩,
  ⟨4322409,4559136⟩,
  ⟨4322068,4558811⟩,
  ⟨4321728,4558487⟩,
  ⟨4321388,4558163⟩,
  ⟨4321048,4557839⟩,
  ⟨4320709,4557515⟩,
  ⟨4320369,4557192⟩,
  ⟨4320030,4556869⟩,
  ⟨4319691,4556546⟩,
  ⟨4319353,4556223⟩,
  ⟨4319014,4555901⟩,
  ⟨4318676,4555579⟩,
  ⟨4318338,4555257⟩,
  ⟨4318001,4554935⟩,
  ⟨4317663,4554613⟩,
  ⟨4317326,4554292⟩,
  ⟨4316989,4553971⟩,
  ⟨4316652,4553650⟩
]

theorem screenA118500Block01280_01312 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01280 screenA118500Boundary01312 screenA118500Rows01280_01312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 1280 screenA118500Rows01280_01312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows01312_01344 : List CellEndpoint := [
  ⟨4316316,4553329⟩,
  ⟨4315979,4553009⟩,
  ⟨4315643,4552689⟩,
  ⟨4315307,4552369⟩,
  ⟨4314972,4552049⟩,
  ⟨4314637,4551729⟩,
  ⟨4314301,4551410⟩,
  ⟨4313966,4551091⟩,
  ⟨4313632,4550772⟩,
  ⟨4313297,4550453⟩,
  ⟨4312963,4550135⟩,
  ⟨4312629,4549817⟩,
  ⟨4312295,4549499⟩,
  ⟨4311962,4549181⟩,
  ⟨4311629,4548863⟩,
  ⟨4311296,4548546⟩,
  ⟨4310963,4548229⟩,
  ⟨4310630,4547912⟩,
  ⟨4310298,4547595⟩,
  ⟨4309966,4547279⟩,
  ⟨4309634,4546963⟩,
  ⟨4309302,4546647⟩,
  ⟨4308970,4546331⟩,
  ⟨4308639,4546015⟩,
  ⟨4308308,4545700⟩,
  ⟨4307977,4545385⟩,
  ⟨4307647,4545070⟩,
  ⟨4307316,4544755⟩,
  ⟨4306986,4544440⟩,
  ⟨4306656,4544126⟩,
  ⟨4306327,4543812⟩,
  ⟨4305997,4543498⟩
]

theorem screenA118500Block01312_01344 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01312 screenA118500Boundary01344 screenA118500Rows01312_01344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 1312 screenA118500Rows01312_01344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows01344_01376 : List CellEndpoint := [
  ⟨4305668,4543184⟩,
  ⟨4305339,4542871⟩,
  ⟨4305010,4542558⟩,
  ⟨4304681,4542245⟩,
  ⟨4304353,4541932⟩,
  ⟨4304025,4541619⟩,
  ⟨4303697,4541307⟩,
  ⟨4303369,4540995⟩,
  ⟨4303042,4540683⟩,
  ⟨4302715,4540371⟩,
  ⟨4302387,4540060⟩,
  ⟨4302061,4539748⟩,
  ⟨4301734,4539437⟩,
  ⟨4301408,4539126⟩,
  ⟨4301081,4538815⟩,
  ⟨4300756,4538505⟩,
  ⟨4300430,4538195⟩,
  ⟨4300104,4537885⟩,
  ⟨4299779,4537575⟩,
  ⟨4299454,4537265⟩,
  ⟨4299129,4536956⟩,
  ⟨4298804,4536646⟩,
  ⟨4298480,4536337⟩,
  ⟨4298156,4536028⟩,
  ⟨4297832,4535720⟩,
  ⟨4297508,4535411⟩,
  ⟨4297184,4535103⟩,
  ⟨4296861,4534795⟩,
  ⟨4296538,4534487⟩,
  ⟨4296215,4534180⟩,
  ⟨4295892,4533872⟩,
  ⟨4295570,4533565⟩
]

theorem screenA118500Block01344_01376 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01344 screenA118500Boundary01376 screenA118500Rows01344_01376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 1344 screenA118500Rows01344_01376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows01376_01408 : List CellEndpoint := [
  ⟨4295247,4533258⟩,
  ⟨4294925,4532951⟩,
  ⟨4294603,4532645⟩,
  ⟨4294282,4532338⟩,
  ⟨4293960,4532032⟩,
  ⟨4293639,4531726⟩,
  ⟨4293318,4531421⟩,
  ⟨4292997,4531115⟩,
  ⟨4292676,4530810⟩,
  ⟨4292356,4530504⟩,
  ⟨4292036,4530200⟩,
  ⟨4291716,4529895⟩,
  ⟨4291396,4529590⟩,
  ⟨4291076,4529286⟩,
  ⟨4290757,4528982⟩,
  ⟨4290438,4528678⟩,
  ⟨4290119,4528374⟩,
  ⟨4289800,4528070⟩,
  ⟨4289482,4527767⟩,
  ⟨4289163,4527464⟩,
  ⟨4288845,4527161⟩,
  ⟨4288527,4526858⟩,
  ⟨4288210,4526556⟩,
  ⟨4287892,4526253⟩,
  ⟨4287575,4525951⟩,
  ⟨4287258,4525649⟩,
  ⟨4286941,4525347⟩,
  ⟨4286624,4525046⟩,
  ⟨4286308,4524744⟩,
  ⟨4285991,4524443⟩,
  ⟨4285675,4524142⟩,
  ⟨4285359,4523841⟩
]

theorem screenA118500Block01376_01408 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01376 screenA118500Boundary01408 screenA118500Rows01376_01408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 1376 screenA118500Rows01376_01408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows01408_01440 : List CellEndpoint := [
  ⟨4285044,4523541⟩,
  ⟨4284728,4523240⟩,
  ⟨4284413,4522940⟩,
  ⟨4284098,4522640⟩,
  ⟨4283783,4522340⟩,
  ⟨4283468,4522041⟩,
  ⟨4283154,4521741⟩,
  ⟨4282840,4521442⟩,
  ⟨4282526,4521143⟩,
  ⟨4282212,4520844⟩,
  ⟨4281898,4520546⟩,
  ⟨4281585,4520247⟩,
  ⟨4281271,4519949⟩,
  ⟨4280958,4519651⟩,
  ⟨4280645,4519353⟩,
  ⟨4280333,4519055⟩,
  ⟨4280020,4518758⟩,
  ⟨4279708,4518460⟩,
  ⟨4279396,4518163⟩,
  ⟨4279084,4517866⟩,
  ⟨4278772,4517569⟩,
  ⟨4278461,4517273⟩,
  ⟨4278150,4516977⟩,
  ⟨4277839,4516680⟩,
  ⟨4277528,4516384⟩,
  ⟨4277217,4516089⟩,
  ⟨4276907,4515793⟩,
  ⟨4276596,4515498⟩,
  ⟨4276286,4515202⟩,
  ⟨4275976,4514907⟩,
  ⟨4275667,4514612⟩,
  ⟨4275357,4514318⟩
]

theorem screenA118500Block01408_01440 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01408 screenA118500Boundary01440 screenA118500Rows01408_01440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 1408 screenA118500Rows01408_01440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows01440_01472 : List CellEndpoint := [
  ⟨4275048,4514023⟩,
  ⟨4274739,4513729⟩,
  ⟨4274430,4513435⟩,
  ⟨4274121,4513141⟩,
  ⟨4273812,4512847⟩,
  ⟨4273504,4512554⟩,
  ⟨4273196,4512260⟩,
  ⟨4272888,4511967⟩,
  ⟨4272580,4511674⟩,
  ⟨4272273,4511381⟩,
  ⟨4271965,4511089⟩,
  ⟨4271658,4510796⟩,
  ⟨4271351,4510504⟩,
  ⟨4271044,4510212⟩,
  ⟨4270738,4509920⟩,
  ⟨4270431,4509628⟩,
  ⟨4270125,4509337⟩,
  ⟨4269819,4509045⟩,
  ⟨4269513,4508754⟩,
  ⟨4269207,4508463⟩,
  ⟨4268902,4508172⟩,
  ⟨4268596,4507882⟩,
  ⟨4268291,4507591⟩,
  ⟨4267986,4507301⟩,
  ⟨4267682,4507011⟩,
  ⟨4267377,4506721⟩,
  ⟨4267073,4506431⟩,
  ⟨4266769,4506142⟩,
  ⟨4266465,4505853⟩,
  ⟨4266161,4505563⟩,
  ⟨4265857,4505274⟩,
  ⟨4265554,4504986⟩
]

theorem screenA118500Block01440_01472 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01440 screenA118500Boundary01472 screenA118500Rows01440_01472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 1440 screenA118500Rows01440_01472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows01472_01504 : List CellEndpoint := [
  ⟨4265251,4504697⟩,
  ⟨4264948,4504408⟩,
  ⟨4264645,4504120⟩,
  ⟨4264342,4503832⟩,
  ⟨4264040,4503544⟩,
  ⟨4263737,4503256⟩,
  ⟨4263435,4502969⟩,
  ⟨4263133,4502681⟩,
  ⟨4262832,4502394⟩,
  ⟨4262530,4502107⟩,
  ⟨4262229,4501820⟩,
  ⟨4261927,4501534⟩,
  ⟨4261626,4501247⟩,
  ⟨4261326,4500961⟩,
  ⟨4261025,4500675⟩,
  ⟨4260724,4500389⟩,
  ⟨4260424,4500103⟩,
  ⟨4260124,4499817⟩,
  ⟨4259824,4499532⟩,
  ⟨4259524,4499247⟩,
  ⟨4259225,4498962⟩,
  ⟨4258925,4498677⟩,
  ⟨4258626,4498392⟩,
  ⟨4258327,4498107⟩,
  ⟨4258028,4497823⟩,
  ⟨4257730,4497539⟩,
  ⟨4257431,4497255⟩,
  ⟨4257133,4496971⟩,
  ⟨4256835,4496687⟩,
  ⟨4256537,4496404⟩,
  ⟨4256239,4496120⟩,
  ⟨4255942,4495837⟩
]

theorem screenA118500Block01472_01504 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01472 screenA118500Boundary01504 screenA118500Rows01472_01504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 1472 screenA118500Rows01472_01504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows01504_01536 : List CellEndpoint := [
  ⟨4255644,4495554⟩,
  ⟨4255347,4495271⟩,
  ⟨4255050,4494988⟩,
  ⟨4254753,4494706⟩,
  ⟨4254457,4494424⟩,
  ⟨4254160,4494141⟩,
  ⟨4253864,4493859⟩,
  ⟨4253568,4493578⟩,
  ⟨4253272,4493296⟩,
  ⟨4252976,4493015⟩,
  ⟨4252680,4492733⟩,
  ⟨4252385,4492452⟩,
  ⟨4252089,4492171⟩,
  ⟨4251794,4491890⟩,
  ⟨4251499,4491610⟩,
  ⟨4251205,4491329⟩,
  ⟨4250910,4491049⟩,
  ⟨4250616,4490769⟩,
  ⟨4250322,4490489⟩,
  ⟨4250028,4490209⟩,
  ⟨4249734,4489929⟩,
  ⟨4249440,4489650⟩,
  ⟨4249146,4489371⟩,
  ⟨4248853,4489092⟩,
  ⟨4248560,4488813⟩,
  ⟨4248267,4488534⟩,
  ⟨4247974,4488255⟩,
  ⟨4247682,4487977⟩,
  ⟨4247389,4487698⟩,
  ⟨4247097,4487420⟩,
  ⟨4246805,4487142⟩,
  ⟨4246513,4486865⟩
]

theorem screenA118500Block01504_01536 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01504 screenA118500Boundary01536 screenA118500Rows01504_01536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 1504 screenA118500Rows01504_01536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows01024_01088 : List CellEndpoint := screenA118500Rows01024_01056++screenA118500Rows01056_01088
theorem screenA118500Block01024_01088 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01024 screenA118500Boundary01088 screenA118500Rows01024_01088 :=
  screenA118500Block01024_01056.append screenA118500Block01056_01088

def screenA118500Rows01088_01152 : List CellEndpoint := screenA118500Rows01088_01120++screenA118500Rows01120_01152
theorem screenA118500Block01088_01152 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01088 screenA118500Boundary01152 screenA118500Rows01088_01152 :=
  screenA118500Block01088_01120.append screenA118500Block01120_01152

def screenA118500Rows01024_01152 : List CellEndpoint := screenA118500Rows01024_01088++screenA118500Rows01088_01152
theorem screenA118500Block01024_01152 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01024 screenA118500Boundary01152 screenA118500Rows01024_01152 :=
  screenA118500Block01024_01088.append screenA118500Block01088_01152

def screenA118500Rows01152_01216 : List CellEndpoint := screenA118500Rows01152_01184++screenA118500Rows01184_01216
theorem screenA118500Block01152_01216 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01152 screenA118500Boundary01216 screenA118500Rows01152_01216 :=
  screenA118500Block01152_01184.append screenA118500Block01184_01216

def screenA118500Rows01216_01280 : List CellEndpoint := screenA118500Rows01216_01248++screenA118500Rows01248_01280
theorem screenA118500Block01216_01280 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01216 screenA118500Boundary01280 screenA118500Rows01216_01280 :=
  screenA118500Block01216_01248.append screenA118500Block01248_01280

def screenA118500Rows01152_01280 : List CellEndpoint := screenA118500Rows01152_01216++screenA118500Rows01216_01280
theorem screenA118500Block01152_01280 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01152 screenA118500Boundary01280 screenA118500Rows01152_01280 :=
  screenA118500Block01152_01216.append screenA118500Block01216_01280

def screenA118500Rows01024_01280 : List CellEndpoint := screenA118500Rows01024_01152++screenA118500Rows01152_01280
theorem screenA118500Block01024_01280 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01024 screenA118500Boundary01280 screenA118500Rows01024_01280 :=
  screenA118500Block01024_01152.append screenA118500Block01152_01280

def screenA118500Rows01280_01344 : List CellEndpoint := screenA118500Rows01280_01312++screenA118500Rows01312_01344
theorem screenA118500Block01280_01344 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01280 screenA118500Boundary01344 screenA118500Rows01280_01344 :=
  screenA118500Block01280_01312.append screenA118500Block01312_01344

def screenA118500Rows01344_01408 : List CellEndpoint := screenA118500Rows01344_01376++screenA118500Rows01376_01408
theorem screenA118500Block01344_01408 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01344 screenA118500Boundary01408 screenA118500Rows01344_01408 :=
  screenA118500Block01344_01376.append screenA118500Block01376_01408

def screenA118500Rows01280_01408 : List CellEndpoint := screenA118500Rows01280_01344++screenA118500Rows01344_01408
theorem screenA118500Block01280_01408 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01280 screenA118500Boundary01408 screenA118500Rows01280_01408 :=
  screenA118500Block01280_01344.append screenA118500Block01344_01408

def screenA118500Rows01408_01472 : List CellEndpoint := screenA118500Rows01408_01440++screenA118500Rows01440_01472
theorem screenA118500Block01408_01472 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01408 screenA118500Boundary01472 screenA118500Rows01408_01472 :=
  screenA118500Block01408_01440.append screenA118500Block01440_01472

def screenA118500Rows01472_01536 : List CellEndpoint := screenA118500Rows01472_01504++screenA118500Rows01504_01536
theorem screenA118500Block01472_01536 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01472 screenA118500Boundary01536 screenA118500Rows01472_01536 :=
  screenA118500Block01472_01504.append screenA118500Block01504_01536

def screenA118500Rows01408_01536 : List CellEndpoint := screenA118500Rows01408_01472++screenA118500Rows01472_01536
theorem screenA118500Block01408_01536 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01408 screenA118500Boundary01536 screenA118500Rows01408_01536 :=
  screenA118500Block01408_01472.append screenA118500Block01472_01536

def screenA118500Rows01280_01536 : List CellEndpoint := screenA118500Rows01280_01408++screenA118500Rows01408_01536
theorem screenA118500Block01280_01536 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01280 screenA118500Boundary01536 screenA118500Rows01280_01536 :=
  screenA118500Block01280_01408.append screenA118500Block01408_01536

def screenA118500Rows01024_01536 : List CellEndpoint := screenA118500Rows01024_01280++screenA118500Rows01280_01536
theorem screenA118500Block01024_01536 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01024 screenA118500Boundary01536 screenA118500Rows01024_01536 :=
  screenA118500Block01024_01280.append screenA118500Block01280_01536

end V8.RealModel.ScreenGrid
