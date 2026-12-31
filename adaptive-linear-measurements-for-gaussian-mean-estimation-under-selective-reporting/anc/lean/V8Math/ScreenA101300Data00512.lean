import V8Math.ScreenA101300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA101300Rows00512_00544 : List CellEndpoint := [
  ⟨4681941,4903064⟩,
  ⟨4681142,4902298⟩,
  ⟨4680345,4901533⟩,
  ⟨4679550,4900769⟩,
  ⟨4678756,4900007⟩,
  ⟨4677963,4899246⟩,
  ⟨4677172,4898487⟩,
  ⟨4676382,4897729⟩,
  ⟨4675594,4896972⟩,
  ⟨4674807,4896217⟩,
  ⟨4674021,4895462⟩,
  ⟨4673237,4894710⟩,
  ⟨4672454,4893958⟩,
  ⟨4671673,4893208⟩,
  ⟨4670893,4892459⟩,
  ⟨4670114,4891712⟩,
  ⟨4669336,4890966⟩,
  ⟨4668560,4890221⟩,
  ⟨4667785,4889478⟩,
  ⟨4667012,4888735⟩,
  ⟨4666240,4887994⟩,
  ⟨4665469,4887255⟩,
  ⟨4664700,4886516⟩,
  ⟨4663932,4885779⟩,
  ⟨4663165,4885043⟩,
  ⟨4662399,4884309⟩,
  ⟨4661635,4883576⟩,
  ⟨4660872,4882844⟩,
  ⟨4660111,4882113⟩,
  ⟨4659351,4881383⟩,
  ⟨4658592,4880655⟩,
  ⟨4657834,4879928⟩
]

theorem screenA101300Block00512_00544 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00512 screenA101300Boundary00544 screenA101300Rows00512_00544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 512 screenA101300Rows00512_00544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows00544_00576 : List CellEndpoint := [
  ⟨4657077,4879202⟩,
  ⟨4656322,4878478⟩,
  ⟨4655568,4877754⟩,
  ⟨4654816,4877032⟩,
  ⟨4654064,4876311⟩,
  ⟨4653314,4875592⟩,
  ⟨4652565,4874873⟩,
  ⟨4651818,4874156⟩,
  ⟨4651071,4873440⟩,
  ⟨4650326,4872725⟩,
  ⟨4649582,4872011⟩,
  ⟨4648840,4871299⟩,
  ⟨4648098,4870587⟩,
  ⟨4647358,4869877⟩,
  ⟨4646619,4869168⟩,
  ⟨4645881,4868461⟩,
  ⟨4645145,4867754⟩,
  ⟨4644409,4867049⟩,
  ⟨4643675,4866344⟩,
  ⟨4642942,4865641⟩,
  ⟨4642210,4864939⟩,
  ⟨4641480,4864239⟩,
  ⟨4640750,4863539⟩,
  ⟨4640022,4862840⟩,
  ⟨4639295,4862143⟩,
  ⟨4638569,4861447⟩,
  ⟨4637845,4860752⟩,
  ⟨4637121,4860058⟩,
  ⟨4636399,4859365⟩,
  ⟨4635677,4858673⟩,
  ⟨4634957,4857983⟩,
  ⟨4634238,4857293⟩
]

theorem screenA101300Block00544_00576 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00544 screenA101300Boundary00576 screenA101300Rows00544_00576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 544 screenA101300Rows00544_00576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows00576_00608 : List CellEndpoint := [
  ⟨4633520,4856605⟩,
  ⟨4632804,4855917⟩,
  ⟨4632088,4855231⟩,
  ⟨4631374,4854546⟩,
  ⟨4630661,4853862⟩,
  ⟨4629949,4853179⟩,
  ⟨4629238,4852497⟩,
  ⟨4628528,4851816⟩,
  ⟨4627819,4851137⟩,
  ⟨4627111,4850458⟩,
  ⟨4626405,4849781⟩,
  ⟨4625699,4849104⟩,
  ⟨4624995,4848429⟩,
  ⟨4624292,4847754⟩,
  ⟨4623589,4847081⟩,
  ⟨4622888,4846409⟩,
  ⟨4622188,4845738⟩,
  ⟨4621489,4845068⟩,
  ⟨4620792,4844399⟩,
  ⟨4620095,4843730⟩,
  ⟨4619399,4843063⟩,
  ⟨4618704,4842397⟩,
  ⟨4618011,4841733⟩,
  ⟨4617318,4841069⟩,
  ⟨4616627,4840406⟩,
  ⟨4615937,4839744⟩,
  ⟨4615247,4839083⟩,
  ⟨4614559,4838423⟩,
  ⟨4613872,4837764⟩,
  ⟨4613185,4837106⟩,
  ⟨4612500,4836450⟩,
  ⟨4611816,4835794⟩
]

theorem screenA101300Block00576_00608 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00576 screenA101300Boundary00608 screenA101300Rows00576_00608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 576 screenA101300Rows00576_00608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows00608_00640 : List CellEndpoint := [
  ⟨4611133,4835139⟩,
  ⟨4610451,4834485⟩,
  ⟨4609770,4833832⟩,
  ⟨4609090,4833180⟩,
  ⟨4608411,4832529⟩,
  ⟨4607733,4831880⟩,
  ⟨4607056,4831231⟩,
  ⟨4606380,4830583⟩,
  ⟨4605705,4829936⟩,
  ⟨4605031,4829290⟩,
  ⟨4604358,4828645⟩,
  ⟨4603686,4828001⟩,
  ⟨4603015,4827358⟩,
  ⟨4602345,4826715⟩,
  ⟨4601676,4826074⟩,
  ⟨4601008,4825434⟩,
  ⟨4600341,4824795⟩,
  ⟨4599675,4824156⟩,
  ⟨4599010,4823519⟩,
  ⟨4598346,4822882⟩,
  ⟨4597683,4822247⟩,
  ⟨4597020,4821612⟩,
  ⟨4596359,4820979⟩,
  ⟨4595699,4820346⟩,
  ⟨4595040,4819714⟩,
  ⟨4594381,4819083⟩,
  ⟨4593724,4818453⟩,
  ⟨4593068,4817824⟩,
  ⟨4592412,4817196⟩,
  ⟨4591757,4816569⟩,
  ⟨4591104,4815942⟩,
  ⟨4590451,4815317⟩
]

theorem screenA101300Block00608_00640 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00608 screenA101300Boundary00640 screenA101300Rows00608_00640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 608 screenA101300Rows00608_00640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows00640_00672 : List CellEndpoint := [
  ⟨4589799,4814692⟩,
  ⟨4589149,4814069⟩,
  ⟨4588499,4813446⟩,
  ⟨4587850,4812824⟩,
  ⟨4587202,4812203⟩,
  ⟨4586554,4811583⟩,
  ⟨4585908,4810964⟩,
  ⟨4585263,4810346⟩,
  ⟨4584619,4809728⟩,
  ⟨4583975,4809112⟩,
  ⟨4583333,4808496⟩,
  ⟨4582691,4807881⟩,
  ⟨4582050,4807268⟩,
  ⟨4581410,4806655⟩,
  ⟨4580771,4806042⟩,
  ⟨4580133,4805431⟩,
  ⟨4579496,4804821⟩,
  ⟨4578860,4804211⟩,
  ⟨4578224,4803602⟩,
  ⟨4577590,4802994⟩,
  ⟨4576956,4802387⟩,
  ⟨4576323,4801781⟩,
  ⟨4575691,4801176⟩,
  ⟨4575060,4800571⟩,
  ⟨4574430,4799968⟩,
  ⟨4573801,4799365⟩,
  ⟨4573172,4798763⟩,
  ⟨4572545,4798162⟩,
  ⟨4571918,4797562⟩,
  ⟨4571292,4796962⟩,
  ⟨4570667,4796363⟩,
  ⟨4570043,4795766⟩
]

theorem screenA101300Block00640_00672 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00640 screenA101300Boundary00672 screenA101300Rows00640_00672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 640 screenA101300Rows00640_00672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows00672_00704 : List CellEndpoint := [
  ⟨4569420,4795169⟩,
  ⟨4568797,4794572⟩,
  ⟨4568176,4793977⟩,
  ⟨4567555,4793382⟩,
  ⟨4566935,4792789⟩,
  ⟨4566316,4792196⟩,
  ⟨4565698,4791604⟩,
  ⟨4565080,4791012⟩,
  ⟨4564464,4790422⟩,
  ⟨4563848,4789832⟩,
  ⟨4563233,4789243⟩,
  ⟨4562619,4788655⟩,
  ⟨4562006,4788068⟩,
  ⟨4561393,4787481⟩,
  ⟨4560782,4786895⟩,
  ⟨4560171,4786310⟩,
  ⟨4559561,4785726⟩,
  ⟨4558952,4785143⟩,
  ⟨4558343,4784560⟩,
  ⟨4557736,4783978⟩,
  ⟨4557129,4783397⟩,
  ⟨4556523,4782817⟩,
  ⟨4555918,4782238⟩,
  ⟨4555313,4781659⟩,
  ⟨4554710,4781081⟩,
  ⟨4554107,4780504⟩,
  ⟨4553505,4779927⟩,
  ⟨4552903,4779351⟩,
  ⟨4552303,4778777⟩,
  ⟨4551703,4778202⟩,
  ⟨4551104,4777629⟩,
  ⟨4550506,4777056⟩
]

theorem screenA101300Block00672_00704 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00672 screenA101300Boundary00704 screenA101300Rows00672_00704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 672 screenA101300Rows00672_00704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows00704_00736 : List CellEndpoint := [
  ⟨4549909,4776484⟩,
  ⟨4549312,4775913⟩,
  ⟨4548717,4775343⟩,
  ⟨4548122,4774773⟩,
  ⟨4547527,4774204⟩,
  ⟨4546934,4773636⟩,
  ⟨4546341,4773068⟩,
  ⟨4545749,4772502⟩,
  ⟨4545158,4771936⟩,
  ⟨4544568,4771370⟩,
  ⟨4543978,4770806⟩,
  ⟨4543389,4770242⟩,
  ⟨4542801,4769679⟩,
  ⟨4542213,4769117⟩,
  ⟨4541627,4768555⟩,
  ⟨4541041,4767994⟩,
  ⟨4540456,4767434⟩,
  ⟨4539871,4766875⟩,
  ⟨4539287,4766316⟩,
  ⟨4538704,4765758⟩,
  ⟨4538122,4765200⟩,
  ⟨4537541,4764644⟩,
  ⟨4536960,4764088⟩,
  ⟨4536380,4763533⟩,
  ⟨4535801,4762978⟩,
  ⟨4535222,4762424⟩,
  ⟨4534644,4761871⟩,
  ⟨4534067,4761319⟩,
  ⟨4533491,4760767⟩,
  ⟨4532915,4760216⟩,
  ⟨4532340,4759666⟩,
  ⟨4531766,4759116⟩
]

theorem screenA101300Block00704_00736 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00704 screenA101300Boundary00736 screenA101300Rows00704_00736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 704 screenA101300Rows00704_00736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows00736_00768 : List CellEndpoint := [
  ⟨4531192,4758567⟩,
  ⟨4530619,4758019⟩,
  ⟨4530047,4757471⟩,
  ⟨4529476,4756924⟩,
  ⟨4528905,4756378⟩,
  ⟨4528335,4755833⟩,
  ⟨4527766,4755288⟩,
  ⟨4527197,4754744⟩,
  ⟨4526629,4754200⟩,
  ⟨4526062,4753657⟩,
  ⟨4525495,4753115⟩,
  ⟨4524930,4752574⟩,
  ⟨4524364,4752033⟩,
  ⟨4523800,4751493⟩,
  ⟨4523236,4750953⟩,
  ⟨4522673,4750414⟩,
  ⟨4522111,4749876⟩,
  ⟨4521549,4749339⟩,
  ⟨4520988,4748802⟩,
  ⟨4520428,4748266⟩,
  ⟨4519868,4747730⟩,
  ⟨4519309,4747195⟩,
  ⟨4518751,4746661⟩,
  ⟨4518193,4746127⟩,
  ⟨4517636,4745594⟩,
  ⟨4517080,4745062⟩,
  ⟨4516524,4744531⟩,
  ⟨4515969,4743999⟩,
  ⟨4515415,4743469⟩,
  ⟨4514861,4742939⟩,
  ⟨4514308,4742410⟩,
  ⟨4513756,4741882⟩
]

theorem screenA101300Block00736_00768 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00736 screenA101300Boundary00768 screenA101300Rows00736_00768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 736 screenA101300Rows00736_00768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows00768_00800 : List CellEndpoint := [
  ⟨4513204,4741354⟩,
  ⟨4512653,4740827⟩,
  ⟨4512102,4740300⟩,
  ⟨4511553,4739774⟩,
  ⟨4511004,4739249⟩,
  ⟨4510455,4738724⟩,
  ⟨4509907,4738200⟩,
  ⟨4509360,4737677⟩,
  ⟨4508814,4737154⟩,
  ⟨4508268,4736632⟩,
  ⟨4507723,4736110⟩,
  ⟨4507178,4735589⟩,
  ⟨4506634,4735069⟩,
  ⟨4506091,4734549⟩,
  ⟨4505548,4734030⟩,
  ⟨4505006,4733512⟩,
  ⟨4504465,4732994⟩,
  ⟨4503924,4732476⟩,
  ⟨4503384,4731960⟩,
  ⟨4502844,4731444⟩,
  ⟨4502306,4730928⟩,
  ⟨4501767,4730413⟩,
  ⟨4501230,4729899⟩,
  ⟨4500693,4729385⟩,
  ⟨4500156,4728872⟩,
  ⟨4499620,4728360⟩,
  ⟨4499085,4727848⟩,
  ⟨4498551,4727337⟩,
  ⟨4498017,4726826⟩,
  ⟨4497483,4726316⟩,
  ⟨4496951,4725806⟩,
  ⟨4496419,4725297⟩
]

theorem screenA101300Block00768_00800 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00768 screenA101300Boundary00800 screenA101300Rows00768_00800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 768 screenA101300Rows00768_00800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows00800_00832 : List CellEndpoint := [
  ⟨4495887,4724789⟩,
  ⟨4495356,4724281⟩,
  ⟨4494826,4723774⟩,
  ⟨4494296,4723267⟩,
  ⟨4493767,4722761⟩,
  ⟨4493238,4722256⟩,
  ⟨4492711,4721751⟩,
  ⟨4492183,4721247⟩,
  ⟨4491657,4720743⟩,
  ⟨4491130,4720240⟩,
  ⟨4490605,4719737⟩,
  ⟨4490080,4719235⟩,
  ⟨4489556,4718734⟩,
  ⟨4489032,4718233⟩,
  ⟨4488509,4717733⟩,
  ⟨4487986,4717233⟩,
  ⟨4487464,4716734⟩,
  ⟨4486943,4716235⟩,
  ⟨4486422,4715737⟩,
  ⟨4485902,4715240⟩,
  ⟨4485382,4714743⟩,
  ⟨4484863,4714247⟩,
  ⟨4484344,4713751⟩,
  ⟨4483826,4713256⟩,
  ⟨4483309,4712761⟩,
  ⟨4482792,4712267⟩,
  ⟨4482276,4711773⟩,
  ⟨4481760,4711280⟩,
  ⟨4481245,4710788⟩,
  ⟨4480731,4710296⟩,
  ⟨4480217,4709804⟩,
  ⟨4479703,4709313⟩
]

theorem screenA101300Block00800_00832 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00800 screenA101300Boundary00832 screenA101300Rows00800_00832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 800 screenA101300Rows00800_00832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows00832_00864 : List CellEndpoint := [
  ⟨4479191,4708823⟩,
  ⟨4478678,4708333⟩,
  ⟨4478167,4707844⟩,
  ⟨4477655,4707355⟩,
  ⟨4477145,4706867⟩,
  ⟨4476635,4706379⟩,
  ⟨4476125,4705892⟩,
  ⟨4475616,4705406⟩,
  ⟨4475108,4704920⟩,
  ⟨4474600,4704434⟩,
  ⟨4474093,4703949⟩,
  ⟨4473586,4703465⟩,
  ⟨4473080,4702981⟩,
  ⟨4472574,4702498⟩,
  ⟨4472069,4702015⟩,
  ⟨4471565,4701533⟩,
  ⟨4471061,4701051⟩,
  ⟨4470557,4700569⟩,
  ⟨4470054,4700089⟩,
  ⟨4469552,4699608⟩,
  ⟨4469050,4699129⟩,
  ⟨4468549,4698650⟩,
  ⟨4468048,4698171⟩,
  ⟨4467548,4697693⟩,
  ⟨4467048,4697215⟩,
  ⟨4466549,4696738⟩,
  ⟨4466050,4696261⟩,
  ⟨4465552,4695785⟩,
  ⟨4465055,4695310⟩,
  ⟨4464557,4694834⟩,
  ⟨4464061,4694360⟩,
  ⟨4463565,4693886⟩
]

theorem screenA101300Block00832_00864 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00832 screenA101300Boundary00864 screenA101300Rows00832_00864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 832 screenA101300Rows00832_00864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows00864_00896 : List CellEndpoint := [
  ⟨4463069,4693412⟩,
  ⟨4462574,4692939⟩,
  ⟨4462080,4692466⟩,
  ⟨4461586,4691994⟩,
  ⟨4461093,4691523⟩,
  ⟨4460600,4691052⟩,
  ⟨4460107,4690581⟩,
  ⟨4459616,4690111⟩,
  ⟨4459124,4689642⟩,
  ⟨4458633,4689172⟩,
  ⟨4458143,4688704⟩,
  ⟨4457653,4688236⟩,
  ⟨4457164,4687768⟩,
  ⟨4456675,4687301⟩,
  ⟨4456187,4686834⟩,
  ⟨4455699,4686368⟩,
  ⟨4455212,4685903⟩,
  ⟨4454725,4685437⟩,
  ⟨4454239,4684973⟩,
  ⟨4453753,4684509⟩,
  ⟨4453268,4684045⟩,
  ⟨4452783,4683582⟩,
  ⟨4452299,4683119⟩,
  ⟨4451815,4682657⟩,
  ⟨4451332,4682195⟩,
  ⟨4450849,4681733⟩,
  ⟨4450367,4681273⟩,
  ⟨4449885,4680812⟩,
  ⟨4449404,4680352⟩,
  ⟨4448923,4679893⟩,
  ⟨4448442,4679434⟩,
  ⟨4447963,4678975⟩
]

theorem screenA101300Block00864_00896 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00864 screenA101300Boundary00896 screenA101300Rows00864_00896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 864 screenA101300Rows00864_00896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows00896_00928 : List CellEndpoint := [
  ⟨4447483,4678517⟩,
  ⟨4447004,4678060⟩,
  ⟨4446526,4677603⟩,
  ⟨4446048,4677146⟩,
  ⟨4445571,4676690⟩,
  ⟨4445094,4676234⟩,
  ⟨4444617,4675779⟩,
  ⟨4444141,4675324⟩,
  ⟨4443666,4674870⟩,
  ⟨4443191,4674416⟩,
  ⟨4442716,4673963⟩,
  ⟨4442242,4673510⟩,
  ⟨4441769,4673058⟩,
  ⟨4441296,4672606⟩,
  ⟨4440823,4672154⟩,
  ⟨4440351,4671703⟩,
  ⟨4439879,4671253⟩,
  ⟨4439408,4670802⟩,
  ⟨4438937,4670353⟩,
  ⟨4438467,4669903⟩,
  ⟨4437997,4669455⟩,
  ⟨4437528,4669006⟩,
  ⟨4437059,4668558⟩,
  ⟨4436591,4668111⟩,
  ⟨4436123,4667664⟩,
  ⟨4435655,4667217⟩,
  ⟨4435188,4666771⟩,
  ⟨4434722,4666326⟩,
  ⟨4434256,4665880⟩,
  ⟨4433790,4665436⟩,
  ⟨4433325,4664991⟩,
  ⟨4432860,4664547⟩
]

theorem screenA101300Block00896_00928 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00896 screenA101300Boundary00928 screenA101300Rows00896_00928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 896 screenA101300Rows00896_00928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows00928_00960 : List CellEndpoint := [
  ⟨4432396,4664104⟩,
  ⟨4431932,4663661⟩,
  ⟨4431469,4663218⟩,
  ⟨4431006,4662776⟩,
  ⟨4430543,4662334⟩,
  ⟨4430081,4661893⟩,
  ⟨4429620,4661452⟩,
  ⟨4429159,4661012⟩,
  ⟨4428698,4660572⟩,
  ⟨4428238,4660132⟩,
  ⟨4427778,4659693⟩,
  ⟨4427319,4659254⟩,
  ⟨4426860,4658816⟩,
  ⟨4426401,4658378⟩,
  ⟨4425943,4657941⟩,
  ⟨4425486,4657504⟩,
  ⟨4425029,4657067⟩,
  ⟨4424572,4656631⟩,
  ⟨4424116,4656196⟩,
  ⟨4423660,4655760⟩,
  ⟨4423205,4655325⟩,
  ⟨4422750,4654891⟩,
  ⟨4422295,4654457⟩,
  ⟨4421841,4654023⟩,
  ⟨4421388,4653590⟩,
  ⟨4420935,4653157⟩,
  ⟨4420482,4652725⟩,
  ⟨4420029,4652293⟩,
  ⟨4419578,4651862⟩,
  ⟨4419126,4651430⟩,
  ⟨4418675,4651000⟩,
  ⟨4418225,4650569⟩
]

theorem screenA101300Block00928_00960 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00928 screenA101300Boundary00960 screenA101300Rows00928_00960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 928 screenA101300Rows00928_00960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows00960_00992 : List CellEndpoint := [
  ⟨4417774,4650140⟩,
  ⟨4417325,4649710⟩,
  ⟨4416875,4649281⟩,
  ⟨4416426,4648852⟩,
  ⟨4415978,4648424⟩,
  ⟨4415530,4647996⟩,
  ⟨4415082,4647569⟩,
  ⟨4414635,4647142⟩,
  ⟨4414188,4646715⟩,
  ⟨4413742,4646289⟩,
  ⟨4413296,4645863⟩,
  ⟨4412851,4645438⟩,
  ⟨4412405,4645013⟩,
  ⟨4411961,4644588⟩,
  ⟨4411517,4644164⟩,
  ⟨4411073,4643740⟩,
  ⟨4410629,4643317⟩,
  ⟨4410186,4642894⟩,
  ⟨4409744,4642471⟩,
  ⟨4409301,4642049⟩,
  ⟨4408860,4641627⟩,
  ⟨4408418,4641206⟩,
  ⟨4407977,4640785⟩,
  ⟨4407537,4640364⟩,
  ⟨4407096,4639944⟩,
  ⟨4406657,4639524⟩,
  ⟨4406217,4639105⟩,
  ⟨4405778,4638686⟩,
  ⟨4405340,4638267⟩,
  ⟨4404902,4637849⟩,
  ⟨4404464,4637431⟩,
  ⟨4404027,4637014⟩
]

theorem screenA101300Block00960_00992 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00960 screenA101300Boundary00992 screenA101300Rows00960_00992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 960 screenA101300Rows00960_00992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows00992_01024 : List CellEndpoint := [
  ⟨4403590,4636596⟩,
  ⟨4403153,4636180⟩,
  ⟨4402717,4635763⟩,
  ⟨4402281,4635347⟩,
  ⟨4401846,4634932⟩,
  ⟨4401411,4634517⟩,
  ⟨4400976,4634102⟩,
  ⟨4400542,4633687⟩,
  ⟨4400109,4633273⟩,
  ⟨4399675,4632860⟩,
  ⟨4399242,4632446⟩,
  ⟨4398810,4632033⟩,
  ⟨4398377,4631621⟩,
  ⟨4397946,4631209⟩,
  ⟨4397514,4630797⟩,
  ⟨4397083,4630386⟩,
  ⟨4396653,4629975⟩,
  ⟨4396222,4629564⟩,
  ⟨4395793,4629154⟩,
  ⟨4395363,4628744⟩,
  ⟨4394934,4628334⟩,
  ⟨4394505,4627925⟩,
  ⟨4394077,4627516⟩,
  ⟨4393649,4627108⟩,
  ⟨4393222,4626700⟩,
  ⟨4392794,4626292⟩,
  ⟨4392368,4625885⟩,
  ⟨4391941,4625478⟩,
  ⟨4391515,4625071⟩,
  ⟨4391090,4624665⟩,
  ⟨4390664,4624259⟩,
  ⟨4390239,4623853⟩
]

theorem screenA101300Block00992_01024 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00992 screenA101300Boundary01024 screenA101300Rows00992_01024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 992 screenA101300Rows00992_01024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows00512_00576 : List CellEndpoint := screenA101300Rows00512_00544++screenA101300Rows00544_00576
theorem screenA101300Block00512_00576 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00512 screenA101300Boundary00576 screenA101300Rows00512_00576 :=
  screenA101300Block00512_00544.append screenA101300Block00544_00576

def screenA101300Rows00576_00640 : List CellEndpoint := screenA101300Rows00576_00608++screenA101300Rows00608_00640
theorem screenA101300Block00576_00640 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00576 screenA101300Boundary00640 screenA101300Rows00576_00640 :=
  screenA101300Block00576_00608.append screenA101300Block00608_00640

def screenA101300Rows00512_00640 : List CellEndpoint := screenA101300Rows00512_00576++screenA101300Rows00576_00640
theorem screenA101300Block00512_00640 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00512 screenA101300Boundary00640 screenA101300Rows00512_00640 :=
  screenA101300Block00512_00576.append screenA101300Block00576_00640

def screenA101300Rows00640_00704 : List CellEndpoint := screenA101300Rows00640_00672++screenA101300Rows00672_00704
theorem screenA101300Block00640_00704 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00640 screenA101300Boundary00704 screenA101300Rows00640_00704 :=
  screenA101300Block00640_00672.append screenA101300Block00672_00704

def screenA101300Rows00704_00768 : List CellEndpoint := screenA101300Rows00704_00736++screenA101300Rows00736_00768
theorem screenA101300Block00704_00768 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00704 screenA101300Boundary00768 screenA101300Rows00704_00768 :=
  screenA101300Block00704_00736.append screenA101300Block00736_00768

def screenA101300Rows00640_00768 : List CellEndpoint := screenA101300Rows00640_00704++screenA101300Rows00704_00768
theorem screenA101300Block00640_00768 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00640 screenA101300Boundary00768 screenA101300Rows00640_00768 :=
  screenA101300Block00640_00704.append screenA101300Block00704_00768

def screenA101300Rows00512_00768 : List CellEndpoint := screenA101300Rows00512_00640++screenA101300Rows00640_00768
theorem screenA101300Block00512_00768 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00512 screenA101300Boundary00768 screenA101300Rows00512_00768 :=
  screenA101300Block00512_00640.append screenA101300Block00640_00768

def screenA101300Rows00768_00832 : List CellEndpoint := screenA101300Rows00768_00800++screenA101300Rows00800_00832
theorem screenA101300Block00768_00832 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00768 screenA101300Boundary00832 screenA101300Rows00768_00832 :=
  screenA101300Block00768_00800.append screenA101300Block00800_00832

def screenA101300Rows00832_00896 : List CellEndpoint := screenA101300Rows00832_00864++screenA101300Rows00864_00896
theorem screenA101300Block00832_00896 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00832 screenA101300Boundary00896 screenA101300Rows00832_00896 :=
  screenA101300Block00832_00864.append screenA101300Block00864_00896

def screenA101300Rows00768_00896 : List CellEndpoint := screenA101300Rows00768_00832++screenA101300Rows00832_00896
theorem screenA101300Block00768_00896 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00768 screenA101300Boundary00896 screenA101300Rows00768_00896 :=
  screenA101300Block00768_00832.append screenA101300Block00832_00896

def screenA101300Rows00896_00960 : List CellEndpoint := screenA101300Rows00896_00928++screenA101300Rows00928_00960
theorem screenA101300Block00896_00960 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00896 screenA101300Boundary00960 screenA101300Rows00896_00960 :=
  screenA101300Block00896_00928.append screenA101300Block00928_00960

def screenA101300Rows00960_01024 : List CellEndpoint := screenA101300Rows00960_00992++screenA101300Rows00992_01024
theorem screenA101300Block00960_01024 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00960 screenA101300Boundary01024 screenA101300Rows00960_01024 :=
  screenA101300Block00960_00992.append screenA101300Block00992_01024

def screenA101300Rows00896_01024 : List CellEndpoint := screenA101300Rows00896_00960++screenA101300Rows00960_01024
theorem screenA101300Block00896_01024 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00896 screenA101300Boundary01024 screenA101300Rows00896_01024 :=
  screenA101300Block00896_00960.append screenA101300Block00960_01024

def screenA101300Rows00768_01024 : List CellEndpoint := screenA101300Rows00768_00896++screenA101300Rows00896_01024
theorem screenA101300Block00768_01024 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00768 screenA101300Boundary01024 screenA101300Rows00768_01024 :=
  screenA101300Block00768_00896.append screenA101300Block00896_01024

def screenA101300Rows00512_01024 : List CellEndpoint := screenA101300Rows00512_00768++screenA101300Rows00768_01024
theorem screenA101300Block00512_01024 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00512 screenA101300Boundary01024 screenA101300Rows00512_01024 :=
  screenA101300Block00512_00768.append screenA101300Block00768_01024

end V8.RealModel.ScreenGrid
