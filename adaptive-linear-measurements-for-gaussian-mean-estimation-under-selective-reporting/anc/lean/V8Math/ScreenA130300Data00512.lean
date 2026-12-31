import V8Math.ScreenA130300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA130300Rows00512_00544 : List CellEndpoint := [
  ⟨4736465,4955326⟩,
  ⟨4735675,4954567⟩,
  ⟨4734887,4953810⟩,
  ⟨4734100,4953054⟩,
  ⟨4733314,4952299⟩,
  ⟨4732530,4951546⟩,
  ⟨4731747,4950794⟩,
  ⟨4730966,4950043⟩,
  ⟨4730186,4949294⟩,
  ⟨4729407,4948546⟩,
  ⟨4728630,4947799⟩,
  ⟨4727854,4947054⟩,
  ⟨4727080,4946310⟩,
  ⟨4726307,4945567⟩,
  ⟨4725535,4944826⟩,
  ⟨4724764,4944086⟩,
  ⟨4723995,4943347⟩,
  ⟨4723227,4942610⟩,
  ⟨4722461,4941873⟩,
  ⟨4721696,4941138⟩,
  ⟨4720932,4940405⟩,
  ⟨4720170,4939672⟩,
  ⟨4719408,4938941⟩,
  ⟨4718649,4938212⟩,
  ⟨4717890,4937483⟩,
  ⟨4717133,4936756⟩,
  ⟨4716377,4936030⟩,
  ⟨4715622,4935305⟩,
  ⟨4714869,4934581⟩,
  ⟨4714117,4933859⟩,
  ⟨4713366,4933138⟩,
  ⟨4712616,4932418⟩
]

theorem screenA130300Block00512_00544 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00512 screenA130300Boundary00544 screenA130300Rows00512_00544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 512 screenA130300Rows00512_00544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows00544_00576 : List CellEndpoint := [
  ⟨4711868,4931700⟩,
  ⟨4711121,4930982⟩,
  ⟨4710375,4930266⟩,
  ⟨4709631,4929551⟩,
  ⟨4708887,4928837⟩,
  ⟨4708145,4928125⟩,
  ⟨4707404,4927413⟩,
  ⟨4706665,4926703⟩,
  ⟨4705927,4925994⟩,
  ⟨4705189,4925287⟩,
  ⟨4704454,4924580⟩,
  ⟨4703719,4923875⟩,
  ⟨4702986,4923170⟩,
  ⟨4702253,4922467⟩,
  ⟨4701522,4921765⟩,
  ⟨4700792,4921065⟩,
  ⟨4700064,4920365⟩,
  ⟨4699336,4919667⟩,
  ⟨4698610,4918970⟩,
  ⟨4697885,4918273⟩,
  ⟨4697161,4917578⟩,
  ⟨4696439,4916885⟩,
  ⟨4695717,4916192⟩,
  ⟨4694997,4915500⟩,
  ⟨4694277,4914810⟩,
  ⟨4693559,4914121⟩,
  ⟨4692843,4913433⟩,
  ⟨4692127,4912745⟩,
  ⟨4691412,4912060⟩,
  ⟨4690699,4911375⟩,
  ⟨4689987,4910691⟩,
  ⟨4689275,4910008⟩
]

theorem screenA130300Block00544_00576 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00544 screenA130300Boundary00576 screenA130300Rows00544_00576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 544 screenA130300Rows00544_00576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows00576_00608 : List CellEndpoint := [
  ⟨4688565,4909327⟩,
  ⟨4687857,4908646⟩,
  ⟨4687149,4907967⟩,
  ⟨4686442,4907289⟩,
  ⟨4685737,4906612⟩,
  ⟨4685032,4905936⟩,
  ⟨4684329,4905260⟩,
  ⟨4683627,4904587⟩,
  ⟨4682926,4903914⟩,
  ⟨4682226,4903242⟩,
  ⟨4681527,4902571⟩,
  ⟨4680829,4901901⟩,
  ⟨4680132,4901233⟩,
  ⟨4679437,4900565⟩,
  ⟨4678742,4899899⟩,
  ⟨4678049,4899233⟩,
  ⟨4677356,4898569⟩,
  ⟨4676665,4897905⟩,
  ⟨4675975,4897243⟩,
  ⟨4675286,4896582⟩,
  ⟨4674598,4895921⟩,
  ⟨4673911,4895262⟩,
  ⟨4673225,4894604⟩,
  ⟨4672540,4893946⟩,
  ⟨4671856,4893290⟩,
  ⟨4671173,4892635⟩,
  ⟨4670491,4891981⟩,
  ⟨4669810,4891328⟩,
  ⟨4669131,4890675⟩,
  ⟨4668452,4890024⟩,
  ⟨4667774,4889374⟩,
  ⟨4667098,4888725⟩
]

theorem screenA130300Block00576_00608 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00576 screenA130300Boundary00608 screenA130300Rows00576_00608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 576 screenA130300Rows00576_00608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows00608_00640 : List CellEndpoint := [
  ⟨4666422,4888076⟩,
  ⟨4665747,4887429⟩,
  ⟨4665074,4886783⟩,
  ⟨4664401,4886138⟩,
  ⟨4663730,4885493⟩,
  ⟨4663059,4884850⟩,
  ⟨4662390,4884208⟩,
  ⟨4661721,4883566⟩,
  ⟨4661053,4882926⟩,
  ⟨4660387,4882286⟩,
  ⟨4659721,4881648⟩,
  ⟨4659057,4881010⟩,
  ⟨4658393,4880373⟩,
  ⟨4657730,4879738⟩,
  ⟨4657069,4879103⟩,
  ⟨4656408,4878469⟩,
  ⟨4655748,4877836⟩,
  ⟨4655090,4877205⟩,
  ⟨4654432,4876574⟩,
  ⟨4653775,4875944⟩,
  ⟨4653119,4875314⟩,
  ⟨4652464,4874686⟩,
  ⟨4651810,4874059⟩,
  ⟨4651157,4873433⟩,
  ⟨4650505,4872807⟩,
  ⟨4649854,4872183⟩,
  ⟨4649204,4871559⟩,
  ⟨4648555,4870936⟩,
  ⟨4647907,4870315⟩,
  ⟨4647259,4869694⟩,
  ⟨4646613,4869074⟩,
  ⟨4645967,4868455⟩
]

theorem screenA130300Block00608_00640 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00608 screenA130300Boundary00640 screenA130300Rows00608_00640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 608 screenA130300Rows00608_00640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows00640_00672 : List CellEndpoint := [
  ⟨4645323,4867836⟩,
  ⟨4644679,4867219⟩,
  ⟨4644036,4866603⟩,
  ⟨4643395,4865987⟩,
  ⟨4642754,4865373⟩,
  ⟨4642114,4864759⟩,
  ⟨4641475,4864146⟩,
  ⟨4640837,4863534⟩,
  ⟨4640199,4862923⟩,
  ⟨4639563,4862313⟩,
  ⟨4638927,4861703⟩,
  ⟨4638293,4861095⟩,
  ⟨4637659,4860487⟩,
  ⟨4637026,4859880⟩,
  ⟨4636394,4859274⟩,
  ⟨4635763,4858669⟩,
  ⟨4635133,4858065⟩,
  ⟨4634504,4857462⟩,
  ⟨4633876,4856859⟩,
  ⟨4633248,4856257⟩,
  ⟨4632622,4855657⟩,
  ⟨4631996,4855057⟩,
  ⟨4631371,4854457⟩,
  ⟨4630747,4853859⟩,
  ⟨4630124,4853262⟩,
  ⟨4629501,4852665⟩,
  ⟨4628880,4852069⟩,
  ⟨4628259,4851474⟩,
  ⟨4627640,4850880⟩,
  ⟨4627021,4850287⟩,
  ⟨4626403,4849694⟩,
  ⟨4625785,4849102⟩
]

theorem screenA130300Block00640_00672 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00640 screenA130300Boundary00672 screenA130300Rows00640_00672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 640 screenA130300Rows00640_00672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows00672_00704 : List CellEndpoint := [
  ⟨4625169,4848511⟩,
  ⟨4624554,4847921⟩,
  ⟨4623939,4847332⟩,
  ⟨4623325,4846744⟩,
  ⟨4622712,4846156⟩,
  ⟨4622100,4845569⟩,
  ⟨4621488,4844983⟩,
  ⟨4620878,4844398⟩,
  ⟨4620268,4843813⟩,
  ⟨4619659,4843230⟩,
  ⟨4619051,4842647⟩,
  ⟨4618444,4842065⟩,
  ⟨4617838,4841483⟩,
  ⟨4617232,4840903⟩,
  ⟨4616627,4840323⟩,
  ⟨4616023,4839744⟩,
  ⟨4615420,4839166⟩,
  ⟨4614817,4838588⟩,
  ⟨4614216,4838012⟩,
  ⟨4613615,4837436⟩,
  ⟨4613015,4836861⟩,
  ⟨4612416,4836286⟩,
  ⟨4611817,4835713⟩,
  ⟨4611220,4835140⟩,
  ⟨4610623,4834568⟩,
  ⟨4610027,4833997⟩,
  ⟨4609431,4833426⟩,
  ⟨4608837,4832856⟩,
  ⟨4608243,4832287⟩,
  ⟨4607650,4831719⟩,
  ⟨4607058,4831152⟩,
  ⟨4606467,4830585⟩
]

theorem screenA130300Block00672_00704 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00672 screenA130300Boundary00704 screenA130300Rows00672_00704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 672 screenA130300Rows00672_00704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows00704_00736 : List CellEndpoint := [
  ⟨4605876,4830019⟩,
  ⟨4605286,4829453⟩,
  ⟨4604697,4828889⟩,
  ⟨4604109,4828325⟩,
  ⟨4603521,4827762⟩,
  ⟨4602934,4827200⟩,
  ⟨4602348,4826638⟩,
  ⟨4601763,4826077⟩,
  ⟨4601178,4825517⟩,
  ⟨4600595,4824958⟩,
  ⟨4600011,4824399⟩,
  ⟨4599429,4823841⟩,
  ⟨4598848,4823284⟩,
  ⟨4598267,4822727⟩,
  ⟨4597687,4822171⟩,
  ⟨4597107,4821616⟩,
  ⟨4596529,4821062⟩,
  ⟨4595951,4820508⟩,
  ⟨4595374,4819955⟩,
  ⟨4594797,4819403⟩,
  ⟨4594222,4818851⟩,
  ⟨4593647,4818300⟩,
  ⟨4593072,4817750⟩,
  ⟨4592499,4817201⟩,
  ⟨4591926,4816652⟩,
  ⟨4591354,4816104⟩,
  ⟨4590783,4815556⟩,
  ⟨4590212,4815010⟩,
  ⟨4589642,4814464⟩,
  ⟨4589073,4813918⟩,
  ⟨4588504,4813374⟩,
  ⟨4587937,4812830⟩
]

theorem screenA130300Block00704_00736 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00704 screenA130300Boundary00736 screenA130300Rows00704_00736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 704 screenA130300Rows00704_00736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows00736_00768 : List CellEndpoint := [
  ⟨4587370,4812287⟩,
  ⟨4586803,4811744⟩,
  ⟨4586238,4811202⟩,
  ⟨4585673,4810661⟩,
  ⟨4585108,4810120⟩,
  ⟨4584545,4809580⟩,
  ⟨4583982,4809041⟩,
  ⟨4583420,4808503⟩,
  ⟨4582858,4807965⟩,
  ⟨4582297,4807428⟩,
  ⟨4581737,4806891⟩,
  ⟨4581178,4806355⟩,
  ⟨4580619,4805820⟩,
  ⟨4580061,4805285⟩,
  ⟨4579504,4804752⟩,
  ⟨4578947,4804218⟩,
  ⟨4578391,4803686⟩,
  ⟨4577835,4803154⟩,
  ⟨4577281,4802623⟩,
  ⟨4576727,4802092⟩,
  ⟨4576173,4801562⟩,
  ⟨4575621,4801033⟩,
  ⟨4575069,4800504⟩,
  ⟨4574517,4799976⟩,
  ⟨4573967,4799448⟩,
  ⟨4573417,4798922⟩,
  ⟨4572867,4798396⟩,
  ⟨4572319,4797870⟩,
  ⟨4571771,4797345⟩,
  ⟨4571223,4796821⟩,
  ⟨4570677,4796297⟩,
  ⟨4570131,4795774⟩
]

theorem screenA130300Block00736_00768 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00736 screenA130300Boundary00768 screenA130300Rows00736_00768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 736 screenA130300Rows00736_00768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows00768_00800 : List CellEndpoint := [
  ⟨4569585,4795252⟩,
  ⟨4569040,4794730⟩,
  ⟨4568496,4794209⟩,
  ⟨4567953,4793689⟩,
  ⟨4567410,4793169⟩,
  ⟨4566868,4792650⟩,
  ⟨4566326,4792131⟩,
  ⟨4565785,4791613⟩,
  ⟨4565245,4791096⟩,
  ⟨4564705,4790579⟩,
  ⟨4564166,4790063⟩,
  ⟨4563628,4789548⟩,
  ⟨4563090,4789033⟩,
  ⟨4562553,4788518⟩,
  ⟨4562017,4788005⟩,
  ⟨4561481,4787492⟩,
  ⟨4560946,4786979⟩,
  ⟨4560411,4786467⟩,
  ⟨4559877,4785956⟩,
  ⟨4559344,4785445⟩,
  ⟨4558811,4784935⟩,
  ⟨4558279,4784426⟩,
  ⟨4557747,4783917⟩,
  ⟨4557216,4783408⟩,
  ⟨4556686,4782901⟩,
  ⟨4556156,4782394⟩,
  ⟨4555627,4781887⟩,
  ⟨4555099,4781381⟩,
  ⟨4554571,4780876⟩,
  ⟨4554044,4780371⟩,
  ⟨4553517,4779867⟩,
  ⟨4552991,4779363⟩
]

theorem screenA130300Block00768_00800 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00768 screenA130300Boundary00800 screenA130300Rows00768_00800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 768 screenA130300Rows00768_00800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows00800_00832 : List CellEndpoint := [
  ⟨4552466,4778860⟩,
  ⟨4551941,4778358⟩,
  ⟨4551417,4777856⟩,
  ⟨4550893,4777355⟩,
  ⟨4550370,4776854⟩,
  ⟨4549847,4776354⟩,
  ⟨4549326,4775854⟩,
  ⟨4548804,4775355⟩,
  ⟨4548284,4774857⟩,
  ⟨4547764,4774359⟩,
  ⟨4547244,4773862⟩,
  ⟨4546725,4773365⟩,
  ⟨4546207,4772869⟩,
  ⟨4545689,4772373⟩,
  ⟨4545172,4771878⟩,
  ⟨4544655,4771384⟩,
  ⟨4544139,4770890⟩,
  ⟨4543624,4770397⟩,
  ⟨4543109,4769904⟩,
  ⟨4542595,4769411⟩,
  ⟨4542081,4768920⟩,
  ⟨4541568,4768429⟩,
  ⟨4541055,4767938⟩,
  ⟨4540543,4767448⟩,
  ⟨4540032,4766959⟩,
  ⟨4539521,4766470⟩,
  ⟨4539011,4765981⟩,
  ⟨4538501,4765493⟩,
  ⟨4537992,4765006⟩,
  ⟨4537483,4764519⟩,
  ⟨4536975,4764033⟩,
  ⟨4536468,4763547⟩
]

theorem screenA130300Block00800_00832 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00800 screenA130300Boundary00832 screenA130300Rows00800_00832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 800 screenA130300Rows00800_00832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows00832_00864 : List CellEndpoint := [
  ⟨4535961,4763062⟩,
  ⟨4535455,4762578⟩,
  ⟨4534949,4762094⟩,
  ⟨4534443,4761610⟩,
  ⟨4533939,4761127⟩,
  ⟨4533435,4760644⟩,
  ⟨4532931,4760163⟩,
  ⟨4532428,4759681⟩,
  ⟨4531925,4759200⟩,
  ⟨4531423,4758720⟩,
  ⟨4530922,4758240⟩,
  ⟨4530421,4757761⟩,
  ⟨4529921,4757282⟩,
  ⟨4529421,4756804⟩,
  ⟨4528922,4756326⟩,
  ⟨4528423,4755849⟩,
  ⟨4527925,4755372⟩,
  ⟨4527427,4754896⟩,
  ⟨4526930,4754420⟩,
  ⟨4526433,4753945⟩,
  ⟨4525937,4753470⟩,
  ⟨4525442,4752996⟩,
  ⟨4524947,4752523⟩,
  ⟨4524452,4752050⟩,
  ⟨4523959,4751577⟩,
  ⟨4523465,4751105⟩,
  ⟨4522972,4750633⟩,
  ⟨4522480,4750162⟩,
  ⟨4521988,4749692⟩,
  ⟨4521497,4749222⟩,
  ⟨4521006,4748752⟩,
  ⟨4520516,4748283⟩
]

theorem screenA130300Block00832_00864 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00832 screenA130300Boundary00864 screenA130300Rows00832_00864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 832 screenA130300Rows00832_00864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows00864_00896 : List CellEndpoint := [
  ⟨4520026,4747814⟩,
  ⟨4519537,4747346⟩,
  ⟨4519048,4746879⟩,
  ⟨4518560,4746412⟩,
  ⟨4518072,4745945⟩,
  ⟨4517585,4745479⟩,
  ⟨4517098,4745014⟩,
  ⟨4516612,4744548⟩,
  ⟨4516127,4744084⟩,
  ⟨4515641,4743620⟩,
  ⟨4515157,4743156⟩,
  ⟨4514673,4742693⟩,
  ⟨4514189,4742230⟩,
  ⟨4513706,4741768⟩,
  ⟨4513223,4741307⟩,
  ⟨4512741,4740845⟩,
  ⟨4512260,4740385⟩,
  ⟨4511778,4739924⟩,
  ⟨4511298,4739465⟩,
  ⟨4510818,4739005⟩,
  ⟨4510338,4738547⟩,
  ⟨4509859,4738088⟩,
  ⟨4509380,4737630⟩,
  ⟨4508902,4737173⟩,
  ⟨4508425,4736716⟩,
  ⟨4507947,4736260⟩,
  ⟨4507471,4735804⟩,
  ⟨4506995,4735348⟩,
  ⟨4506519,4734893⟩,
  ⟨4506044,4734439⟩,
  ⟨4505569,4733985⟩,
  ⟨4505095,4733531⟩
]

theorem screenA130300Block00864_00896 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00864 screenA130300Boundary00896 screenA130300Rows00864_00896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 864 screenA130300Rows00864_00896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows00896_00928 : List CellEndpoint := [
  ⟨4504621,4733078⟩,
  ⟨4504148,4732626⟩,
  ⟨4503675,4732173⟩,
  ⟨4503203,4731722⟩,
  ⟨4502731,4731270⟩,
  ⟨4502259,4730820⟩,
  ⟨4501789,4730369⟩,
  ⟨4501318,4729919⟩,
  ⟨4500848,4729470⟩,
  ⟨4500379,4729021⟩,
  ⟨4499910,4728572⟩,
  ⟨4499441,4728124⟩,
  ⟨4498973,4727677⟩,
  ⟨4498506,4727230⟩,
  ⟨4498039,4726783⟩,
  ⟨4497572,4726337⟩,
  ⟨4497106,4725891⟩,
  ⟨4496640,4725446⟩,
  ⟨4496175,4725001⟩,
  ⟨4495710,4724556⟩,
  ⟨4495246,4724112⟩,
  ⟨4494782,4723669⟩,
  ⟨4494319,4723226⟩,
  ⟨4493856,4722783⟩,
  ⟨4493393,4722341⟩,
  ⟨4492931,4721899⟩,
  ⟨4492470,4721458⟩,
  ⟨4492009,4721017⟩,
  ⟨4491548,4720576⟩,
  ⟨4491088,4720136⟩,
  ⟨4490628,4719697⟩,
  ⟨4490169,4719257⟩
]

theorem screenA130300Block00896_00928 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00896 screenA130300Boundary00928 screenA130300Rows00896_00928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 896 screenA130300Rows00896_00928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows00928_00960 : List CellEndpoint := [
  ⟨4489710,4718819⟩,
  ⟨4489252,4718380⟩,
  ⟨4488794,4717943⟩,
  ⟨4488336,4717505⟩,
  ⟨4487879,4717068⟩,
  ⟨4487423,4716632⟩,
  ⟨4486966,4716196⟩,
  ⟨4486511,4715760⟩,
  ⟨4486055,4715325⟩,
  ⟨4485601,4714890⟩,
  ⟨4485146,4714455⟩,
  ⟨4484692,4714021⟩,
  ⟨4484239,4713588⟩,
  ⟨4483786,4713155⟩,
  ⟨4483333,4712722⟩,
  ⟨4482881,4712290⟩,
  ⟨4482429,4711858⟩,
  ⟨4481978,4711426⟩,
  ⟨4481527,4710995⟩,
  ⟨4481077,4710565⟩,
  ⟨4480627,4710135⟩,
  ⟨4480177,4709705⟩,
  ⟨4479728,4709276⟩,
  ⟨4479280,4708847⟩,
  ⟨4478831,4708418⟩,
  ⟨4478383,4707990⟩,
  ⟨4477936,4707562⟩,
  ⟨4477489,4707135⟩,
  ⟨4477042,4706708⟩,
  ⟨4476596,4706282⟩,
  ⟨4476151,4705856⟩,
  ⟨4475705,4705430⟩
]

theorem screenA130300Block00928_00960 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00928 screenA130300Boundary00960 screenA130300Rows00928_00960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 928 screenA130300Rows00928_00960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows00960_00992 : List CellEndpoint := [
  ⟨4475261,4705005⟩,
  ⟨4474816,4704580⟩,
  ⟨4474372,4704156⟩,
  ⟨4473929,4703732⟩,
  ⟨4473485,4703308⟩,
  ⟨4473043,4702885⟩,
  ⟨4472600,4702462⟩,
  ⟨4472158,4702040⟩,
  ⟨4471717,4701618⟩,
  ⟨4471276,4701196⟩,
  ⟨4470835,4700775⟩,
  ⟨4470395,4700354⟩,
  ⟨4469955,4699934⟩,
  ⟨4469516,4699514⟩,
  ⟨4469077,4699094⟩,
  ⟨4468638,4698675⟩,
  ⟨4468200,4698256⟩,
  ⟨4467762,4697838⟩,
  ⟨4467325,4697419⟩,
  ⟨4466888,4697002⟩,
  ⟨4466451,4696585⟩,
  ⟨4466015,4696168⟩,
  ⟨4465579,4695751⟩,
  ⟨4465144,4695335⟩,
  ⟨4464709,4694920⟩,
  ⟨4464274,4694504⟩,
  ⟨4463840,4694089⟩,
  ⟨4463406,4693675⟩,
  ⟨4462973,4693261⟩,
  ⟨4462540,4692847⟩,
  ⟨4462108,4692434⟩,
  ⟨4461675,4692021⟩
]

theorem screenA130300Block00960_00992 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00960 screenA130300Boundary00992 screenA130300Rows00960_00992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 960 screenA130300Rows00960_00992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows00992_01024 : List CellEndpoint := [
  ⟨4461244,4691608⟩,
  ⟨4460812,4691196⟩,
  ⟨4460381,4690784⟩,
  ⟨4459951,4690373⟩,
  ⟨4459521,4689961⟩,
  ⟨4459091,4689551⟩,
  ⟨4458661,4689140⟩,
  ⟨4458232,4688731⟩,
  ⟨4457804,4688321⟩,
  ⟨4457376,4687912⟩,
  ⟨4456948,4687503⟩,
  ⟨4456520,4687095⟩,
  ⟨4456093,4686687⟩,
  ⟨4455667,4686279⟩,
  ⟨4455240,4685872⟩,
  ⟨4454814,4685465⟩,
  ⟨4454389,4685058⟩,
  ⟨4453964,4684652⟩,
  ⟨4453539,4684246⟩,
  ⟨4453115,4683841⟩,
  ⟨4452691,4683435⟩,
  ⟨4452267,4683031⟩,
  ⟨4451844,4682626⟩,
  ⟨4451421,4682222⟩,
  ⟨4450999,4681819⟩,
  ⟨4450577,4681416⟩,
  ⟨4450155,4681013⟩,
  ⟨4449734,4680610⟩,
  ⟨4449313,4680208⟩,
  ⟨4448892,4679806⟩,
  ⟨4448472,4679405⟩,
  ⟨4448052,4679004⟩
]

theorem screenA130300Block00992_01024 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00992 screenA130300Boundary01024 screenA130300Rows00992_01024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 992 screenA130300Rows00992_01024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows00512_00576 : List CellEndpoint := screenA130300Rows00512_00544++screenA130300Rows00544_00576
theorem screenA130300Block00512_00576 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00512 screenA130300Boundary00576 screenA130300Rows00512_00576 :=
  screenA130300Block00512_00544.append screenA130300Block00544_00576

def screenA130300Rows00576_00640 : List CellEndpoint := screenA130300Rows00576_00608++screenA130300Rows00608_00640
theorem screenA130300Block00576_00640 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00576 screenA130300Boundary00640 screenA130300Rows00576_00640 :=
  screenA130300Block00576_00608.append screenA130300Block00608_00640

def screenA130300Rows00512_00640 : List CellEndpoint := screenA130300Rows00512_00576++screenA130300Rows00576_00640
theorem screenA130300Block00512_00640 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00512 screenA130300Boundary00640 screenA130300Rows00512_00640 :=
  screenA130300Block00512_00576.append screenA130300Block00576_00640

def screenA130300Rows00640_00704 : List CellEndpoint := screenA130300Rows00640_00672++screenA130300Rows00672_00704
theorem screenA130300Block00640_00704 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00640 screenA130300Boundary00704 screenA130300Rows00640_00704 :=
  screenA130300Block00640_00672.append screenA130300Block00672_00704

def screenA130300Rows00704_00768 : List CellEndpoint := screenA130300Rows00704_00736++screenA130300Rows00736_00768
theorem screenA130300Block00704_00768 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00704 screenA130300Boundary00768 screenA130300Rows00704_00768 :=
  screenA130300Block00704_00736.append screenA130300Block00736_00768

def screenA130300Rows00640_00768 : List CellEndpoint := screenA130300Rows00640_00704++screenA130300Rows00704_00768
theorem screenA130300Block00640_00768 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00640 screenA130300Boundary00768 screenA130300Rows00640_00768 :=
  screenA130300Block00640_00704.append screenA130300Block00704_00768

def screenA130300Rows00512_00768 : List CellEndpoint := screenA130300Rows00512_00640++screenA130300Rows00640_00768
theorem screenA130300Block00512_00768 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00512 screenA130300Boundary00768 screenA130300Rows00512_00768 :=
  screenA130300Block00512_00640.append screenA130300Block00640_00768

def screenA130300Rows00768_00832 : List CellEndpoint := screenA130300Rows00768_00800++screenA130300Rows00800_00832
theorem screenA130300Block00768_00832 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00768 screenA130300Boundary00832 screenA130300Rows00768_00832 :=
  screenA130300Block00768_00800.append screenA130300Block00800_00832

def screenA130300Rows00832_00896 : List CellEndpoint := screenA130300Rows00832_00864++screenA130300Rows00864_00896
theorem screenA130300Block00832_00896 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00832 screenA130300Boundary00896 screenA130300Rows00832_00896 :=
  screenA130300Block00832_00864.append screenA130300Block00864_00896

def screenA130300Rows00768_00896 : List CellEndpoint := screenA130300Rows00768_00832++screenA130300Rows00832_00896
theorem screenA130300Block00768_00896 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00768 screenA130300Boundary00896 screenA130300Rows00768_00896 :=
  screenA130300Block00768_00832.append screenA130300Block00832_00896

def screenA130300Rows00896_00960 : List CellEndpoint := screenA130300Rows00896_00928++screenA130300Rows00928_00960
theorem screenA130300Block00896_00960 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00896 screenA130300Boundary00960 screenA130300Rows00896_00960 :=
  screenA130300Block00896_00928.append screenA130300Block00928_00960

def screenA130300Rows00960_01024 : List CellEndpoint := screenA130300Rows00960_00992++screenA130300Rows00992_01024
theorem screenA130300Block00960_01024 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00960 screenA130300Boundary01024 screenA130300Rows00960_01024 :=
  screenA130300Block00960_00992.append screenA130300Block00992_01024

def screenA130300Rows00896_01024 : List CellEndpoint := screenA130300Rows00896_00960++screenA130300Rows00960_01024
theorem screenA130300Block00896_01024 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00896 screenA130300Boundary01024 screenA130300Rows00896_01024 :=
  screenA130300Block00896_00960.append screenA130300Block00960_01024

def screenA130300Rows00768_01024 : List CellEndpoint := screenA130300Rows00768_00896++screenA130300Rows00896_01024
theorem screenA130300Block00768_01024 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00768 screenA130300Boundary01024 screenA130300Rows00768_01024 :=
  screenA130300Block00768_00896.append screenA130300Block00896_01024

def screenA130300Rows00512_01024 : List CellEndpoint := screenA130300Rows00512_00768++screenA130300Rows00768_01024
theorem screenA130300Block00512_01024 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00512 screenA130300Boundary01024 screenA130300Rows00512_01024 :=
  screenA130300Block00512_00768.append screenA130300Block00768_01024

end V8.RealModel.ScreenGrid
