import V8Math.ScreenA118500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA118500Rows00512_00544 : List CellEndpoint := [
  ⟨4714595,4934359⟩,
  ⟨4713802,4933597⟩,
  ⟨4713010,4932836⟩,
  ⟨4712220,4932077⟩,
  ⟨4711431,4931320⟩,
  ⟨4710643,4930563⟩,
  ⟨4709857,4929808⟩,
  ⟨4709072,4929055⟩,
  ⟨4708289,4928302⟩,
  ⟨4707507,4927551⟩,
  ⟨4706727,4926802⟩,
  ⟨4705947,4926053⟩,
  ⟨4705170,4925307⟩,
  ⟨4704393,4924561⟩,
  ⟨4703618,4923817⟩,
  ⟨4702844,4923074⟩,
  ⟨4702072,4922332⟩,
  ⟨4701301,4921591⟩,
  ⟨4700531,4920852⟩,
  ⟨4699762,4920114⟩,
  ⟨4698995,4919378⟩,
  ⟨4698230,4918643⟩,
  ⟨4697465,4917909⟩,
  ⟨4696702,4917176⟩,
  ⟨4695940,4916444⟩,
  ⟨4695180,4915714⟩,
  ⟨4694420,4914985⟩,
  ⟨4693662,4914258⟩,
  ⟨4692906,4913531⟩,
  ⟨4692150,4912806⟩,
  ⟨4691396,4912082⟩,
  ⟨4690644,4911359⟩
]

theorem screenA118500Block00512_00544 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00512 screenA118500Boundary00544 screenA118500Rows00512_00544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 512 screenA118500Rows00512_00544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows00544_00576 : List CellEndpoint := [
  ⟨4689892,4910638⟩,
  ⟨4689142,4909918⟩,
  ⟨4688393,4909199⟩,
  ⟨4687645,4908481⟩,
  ⟨4686898,4907764⟩,
  ⟨4686153,4907049⟩,
  ⟨4685409,4906335⟩,
  ⟨4684666,4905622⟩,
  ⟨4683925,4904910⟩,
  ⟨4683185,4904199⟩,
  ⟨4682446,4903490⟩,
  ⟨4681708,4902782⟩,
  ⟨4680971,4902075⟩,
  ⟨4680236,4901369⟩,
  ⟨4679501,4900664⟩,
  ⟨4678768,4899961⟩,
  ⟨4678037,4899258⟩,
  ⟨4677306,4898557⟩,
  ⟨4676577,4897857⟩,
  ⟨4675848,4897158⟩,
  ⟨4675121,4896460⟩,
  ⟨4674396,4895764⟩,
  ⟨4673671,4895068⟩,
  ⟨4672947,4894374⟩,
  ⟨4672225,4893681⟩,
  ⟨4671504,4892989⟩,
  ⟨4670784,4892298⟩,
  ⟨4670065,4891608⟩,
  ⟨4669347,4890919⟩,
  ⟨4668631,4890232⟩,
  ⟨4667915,4889545⟩,
  ⟨4667201,4888860⟩
]

theorem screenA118500Block00544_00576 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00544 screenA118500Boundary00576 screenA118500Rows00544_00576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 544 screenA118500Rows00544_00576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows00576_00608 : List CellEndpoint := [
  ⟨4666488,4888176⟩,
  ⟨4665776,4887492⟩,
  ⟨4665065,4886810⟩,
  ⟨4664356,4886129⟩,
  ⟨4663647,4885449⟩,
  ⟨4662939,4884771⟩,
  ⟨4662233,4884093⟩,
  ⟨4661528,4883416⟩,
  ⟨4660824,4882741⟩,
  ⟨4660121,4882066⟩,
  ⟨4659419,4881393⟩,
  ⟨4658718,4880720⟩,
  ⟨4658018,4880049⟩,
  ⟨4657319,4879379⟩,
  ⟨4656622,4878709⟩,
  ⟨4655925,4878041⟩,
  ⟨4655230,4877374⟩,
  ⟨4654536,4876708⟩,
  ⟨4653842,4876043⟩,
  ⟨4653150,4875379⟩,
  ⟨4652459,4874716⟩,
  ⟨4651769,4874054⟩,
  ⟨4651080,4873393⟩,
  ⟨4650392,4872733⟩,
  ⟨4649705,4872074⟩,
  ⟨4649019,4871416⟩,
  ⟨4648335,4870759⟩,
  ⟨4647651,4870104⟩,
  ⟨4646968,4869449⟩,
  ⟨4646286,4868795⟩,
  ⟨4645606,4868142⟩,
  ⟨4644926,4867490⟩
]

theorem screenA118500Block00576_00608 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00576 screenA118500Boundary00608 screenA118500Rows00576_00608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 576 screenA118500Rows00576_00608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows00608_00640 : List CellEndpoint := [
  ⟨4644247,4866839⟩,
  ⟨4643570,4866189⟩,
  ⟨4642893,4865540⟩,
  ⟨4642218,4864893⟩,
  ⟨4641543,4864246⟩,
  ⟨4640870,4863600⟩,
  ⟨4640197,4862955⟩,
  ⟨4639526,4862311⟩,
  ⟨4638855,4861668⟩,
  ⟨4638186,4861026⟩,
  ⟨4637517,4860384⟩,
  ⟨4636850,4859744⟩,
  ⟨4636183,4859105⟩,
  ⟨4635517,4858467⟩,
  ⟨4634853,4857829⟩,
  ⟨4634189,4857193⟩,
  ⟨4633527,4856558⟩,
  ⟨4632865,4855923⟩,
  ⟨4632204,4855290⟩,
  ⟨4631545,4854657⟩,
  ⟨4630886,4854025⟩,
  ⟨4630228,4853395⟩,
  ⟨4629571,4852765⟩,
  ⟨4628915,4852136⟩,
  ⟨4628260,4851508⟩,
  ⟨4627606,4850881⟩,
  ⟨4626953,4850255⟩,
  ⟨4626301,4849630⟩,
  ⟨4625650,4849005⟩,
  ⟨4625000,4848382⟩,
  ⟨4624351,4847759⟩,
  ⟨4623702,4847138⟩
]

theorem screenA118500Block00608_00640 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00608 screenA118500Boundary00640 screenA118500Rows00608_00640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 608 screenA118500Rows00608_00640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows00640_00672 : List CellEndpoint := [
  ⟨4623055,4846517⟩,
  ⟨4622408,4845897⟩,
  ⟨4621763,4845278⟩,
  ⟨4621118,4844660⟩,
  ⟨4620474,4844043⟩,
  ⟨4619831,4843427⟩,
  ⟨4619190,4842811⟩,
  ⟨4618549,4842197⟩,
  ⟨4617908,4841583⟩,
  ⟨4617269,4840971⟩,
  ⟨4616631,4840359⟩,
  ⟨4615994,4839748⟩,
  ⟨4615357,4839137⟩,
  ⟨4614721,4838528⟩,
  ⟨4614087,4837920⟩,
  ⟨4613453,4837312⟩,
  ⟨4612820,4836706⟩,
  ⟨4612188,4836100⟩,
  ⟨4611557,4835495⟩,
  ⟨4610926,4834891⟩,
  ⟨4610297,4834287⟩,
  ⟨4609668,4833685⟩,
  ⟨4609041,4833083⟩,
  ⟨4608414,4832482⟩,
  ⟨4607788,4831882⟩,
  ⟨4607163,4831283⟩,
  ⟨4606539,4830685⟩,
  ⟨4605915,4830088⟩,
  ⟨4605293,4829491⟩,
  ⟨4604671,4828895⟩,
  ⟨4604050,4828300⟩,
  ⟨4603430,4827706⟩
]

theorem screenA118500Block00640_00672 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00640 screenA118500Boundary00672 screenA118500Rows00640_00672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 640 screenA118500Rows00640_00672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows00672_00704 : List CellEndpoint := [
  ⟨4602811,4827113⟩,
  ⟨4602193,4826520⟩,
  ⟨4601575,4825928⟩,
  ⟨4600959,4825338⟩,
  ⟨4600343,4824747⟩,
  ⟨4599728,4824158⟩,
  ⟨4599114,4823570⟩,
  ⟨4598501,4822982⟩,
  ⟨4597888,4822395⟩,
  ⟨4597277,4821809⟩,
  ⟨4596666,4821224⟩,
  ⟨4596056,4820639⟩,
  ⟨4595447,4820055⟩,
  ⟨4594838,4819473⟩,
  ⟨4594231,4818890⟩,
  ⟨4593624,4818309⟩,
  ⟨4593018,4817728⟩,
  ⟨4592413,4817149⟩,
  ⟨4591809,4816570⟩,
  ⟨4591205,4815991⟩,
  ⟨4590602,4815414⟩,
  ⟨4590001,4814837⟩,
  ⟨4589399,4814261⟩,
  ⟨4588799,4813686⟩,
  ⟨4588200,4813112⟩,
  ⟨4587601,4812538⟩,
  ⟨4587003,4811965⟩,
  ⟨4586406,4811393⟩,
  ⟨4585809,4810822⟩,
  ⟨4585214,4810251⟩,
  ⟨4584619,4809681⟩,
  ⟨4584025,4809112⟩
]

theorem screenA118500Block00672_00704 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00672 screenA118500Boundary00704 screenA118500Rows00672_00704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 672 screenA118500Rows00672_00704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows00704_00736 : List CellEndpoint := [
  ⟨4583431,4808544⟩,
  ⟨4582839,4807976⟩,
  ⟨4582247,4807409⟩,
  ⟨4581656,4806843⟩,
  ⟨4581066,4806277⟩,
  ⟨4580476,4805713⟩,
  ⟨4579888,4805149⟩,
  ⟨4579300,4804586⟩,
  ⟨4578712,4804023⟩,
  ⟨4578126,4803461⟩,
  ⟨4577540,4802900⟩,
  ⟨4576955,4802340⟩,
  ⟨4576371,4801780⟩,
  ⟨4575788,4801222⟩,
  ⟨4575205,4800663⟩,
  ⟨4574623,4800106⟩,
  ⟨4574042,4799549⟩,
  ⟨4573461,4798993⟩,
  ⟨4572881,4798438⟩,
  ⟨4572302,4797883⟩,
  ⟨4571724,4797330⟩,
  ⟨4571147,4796776⟩,
  ⟨4570570,4796224⟩,
  ⟨4569994,4795672⟩,
  ⟨4569418,4795121⟩,
  ⟨4568844,4794571⟩,
  ⟨4568270,4794021⟩,
  ⟨4567696,4793472⟩,
  ⟨4567124,4792924⟩,
  ⟨4566552,4792376⟩,
  ⟨4565981,4791829⟩,
  ⟨4565411,4791283⟩
]

theorem screenA118500Block00704_00736 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00704 screenA118500Boundary00736 screenA118500Rows00704_00736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 704 screenA118500Rows00704_00736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows00736_00768 : List CellEndpoint := [
  ⟨4564841,4790738⟩,
  ⟨4564272,4790193⟩,
  ⟨4563704,4789649⟩,
  ⟨4563136,4789105⟩,
  ⟨4562569,4788562⟩,
  ⟨4562003,4788020⟩,
  ⟨4561438,4787479⟩,
  ⟨4560873,4786938⟩,
  ⟨4560309,4786398⟩,
  ⟨4559746,4785858⟩,
  ⟨4559183,4785320⟩,
  ⟨4558621,4784782⟩,
  ⟨4558060,4784244⟩,
  ⟨4557499,4783707⟩,
  ⟨4556939,4783171⟩,
  ⟨4556380,4782636⟩,
  ⟨4555821,4782101⟩,
  ⟨4555263,4781567⟩,
  ⟨4554706,4781033⟩,
  ⟨4554150,4780500⟩,
  ⟨4553594,4779968⟩,
  ⟨4553039,4779437⟩,
  ⟨4552484,4778906⟩,
  ⟨4551930,4778375⟩,
  ⟨4551377,4777846⟩,
  ⟨4550825,4777317⟩,
  ⟨4550273,4776789⟩,
  ⟨4549721,4776261⟩,
  ⟨4549171,4775734⟩,
  ⟨4548621,4775207⟩,
  ⟨4548072,4774682⟩,
  ⟨4547523,4774156⟩
]

theorem screenA118500Block00736_00768 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00736 screenA118500Boundary00768 screenA118500Rows00736_00768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 736 screenA118500Rows00736_00768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows00768_00800 : List CellEndpoint := [
  ⟨4546975,4773632⟩,
  ⟨4546428,4773108⟩,
  ⟨4545881,4772585⟩,
  ⟨4545335,4772062⟩,
  ⟨4544790,4771540⟩,
  ⟨4544245,4771019⟩,
  ⟨4543701,4770498⟩,
  ⟨4543158,4769978⟩,
  ⟨4542615,4769458⟩,
  ⟨4542073,4768939⟩,
  ⟨4541532,4768421⟩,
  ⟨4540991,4767903⟩,
  ⟨4540451,4767386⟩,
  ⟨4539911,4766870⟩,
  ⟨4539372,4766354⟩,
  ⟨4538834,4765839⟩,
  ⟨4538296,4765324⟩,
  ⟨4537759,4764810⟩,
  ⟨4537223,4764297⟩,
  ⟨4536687,4763784⟩,
  ⟨4536152,4763272⟩,
  ⟨4535617,4762760⟩,
  ⟨4535083,4762249⟩,
  ⟨4534550,4761738⟩,
  ⟨4534017,4761229⟩,
  ⟨4533485,4760719⟩,
  ⟨4532953,4760211⟩,
  ⟨4532423,4759703⟩,
  ⟨4531892,4759195⟩,
  ⟨4531363,4758688⟩,
  ⟨4530834,4758182⟩,
  ⟨4530305,4757676⟩
]

theorem screenA118500Block00768_00800 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00768 screenA118500Boundary00800 screenA118500Rows00768_00800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 768 screenA118500Rows00768_00800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows00800_00832 : List CellEndpoint := [
  ⟨4529777,4757171⟩,
  ⟨4529250,4756667⟩,
  ⟨4528723,4756163⟩,
  ⟨4528197,4755659⟩,
  ⟨4527672,4755156⟩,
  ⟨4527147,4754654⟩,
  ⟨4526623,4754152⟩,
  ⟨4526099,4753651⟩,
  ⟨4525576,4753151⟩,
  ⟨4525053,4752651⟩,
  ⟨4524532,4752151⟩,
  ⟨4524010,4751653⟩,
  ⟨4523490,4751154⟩,
  ⟨4522969,4750657⟩,
  ⟨4522450,4750159⟩,
  ⟨4521931,4749663⟩,
  ⟨4521412,4749167⟩,
  ⟨4520895,4748671⟩,
  ⟨4520377,4748177⟩,
  ⟨4519861,4747682⟩,
  ⟨4519345,4747188⟩,
  ⟨4518829,4746695⟩,
  ⟨4518314,4746203⟩,
  ⟨4517800,4745710⟩,
  ⟨4517286,4745219⟩,
  ⟨4516773,4744728⟩,
  ⟨4516260,4744237⟩,
  ⟨4515748,4743748⟩,
  ⟨4515237,4743258⟩,
  ⟨4514726,4742769⟩,
  ⟨4514215,4742281⟩,
  ⟨4513705,4741793⟩
]

theorem screenA118500Block00800_00832 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00800 screenA118500Boundary00832 screenA118500Rows00800_00832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 800 screenA118500Rows00800_00832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows00832_00864 : List CellEndpoint := [
  ⟨4513196,4741306⟩,
  ⟨4512687,4740819⟩,
  ⟨4512179,4740333⟩,
  ⟨4511672,4739848⟩,
  ⟨4511165,4739363⟩,
  ⟨4510658,4738878⟩,
  ⟨4510152,4738394⟩,
  ⟨4509647,4737911⟩,
  ⟨4509142,4737428⟩,
  ⟨4508638,4736945⟩,
  ⟨4508134,4736463⟩,
  ⟨4507631,4735982⟩,
  ⟨4507128,4735501⟩,
  ⟨4506626,4735021⟩,
  ⟨4506124,4734541⟩,
  ⟨4505623,4734062⟩,
  ⟨4505123,4733583⟩,
  ⟨4504623,4733105⟩,
  ⟨4504123,4732627⟩,
  ⟨4503624,4732150⟩,
  ⟨4503126,4731673⟩,
  ⟨4502628,4731197⟩,
  ⟨4502131,4730722⟩,
  ⟨4501634,4730247⟩,
  ⟨4501138,4729772⟩,
  ⟨4500642,4729298⟩,
  ⟨4500147,4728824⟩,
  ⟨4499652,4728351⟩,
  ⟨4499158,4727879⟩,
  ⟨4498665,4727406⟩,
  ⟨4498172,4726935⟩,
  ⟨4497679,4726464⟩
]

theorem screenA118500Block00832_00864 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00832 screenA118500Boundary00864 screenA118500Rows00832_00864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 832 screenA118500Rows00832_00864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows00864_00896 : List CellEndpoint := [
  ⟨4497187,4725993⟩,
  ⟨4496696,4725523⟩,
  ⟨4496205,4725054⟩,
  ⟨4495714,4724585⟩,
  ⟨4495224,4724116⟩,
  ⟨4494735,4723648⟩,
  ⟨4494246,4723180⟩,
  ⟨4493757,4722713⟩,
  ⟨4493269,4722247⟩,
  ⟨4492782,4721781⟩,
  ⟨4492295,4721315⟩,
  ⟨4491809,4720850⟩,
  ⟨4491323,4720385⟩,
  ⟨4490837,4719921⟩,
  ⟨4490353,4719458⟩,
  ⟨4489868,4718994⟩,
  ⟨4489384,4718532⟩,
  ⟨4488901,4718069⟩,
  ⟨4488418,4717608⟩,
  ⟨4487936,4717147⟩,
  ⟨4487454,4716686⟩,
  ⟨4486972,4716226⟩,
  ⟨4486492,4715766⟩,
  ⟨4486011,4715306⟩,
  ⟨4485531,4714848⟩,
  ⟨4485052,4714389⟩,
  ⟨4484573,4713931⟩,
  ⟨4484095,4713474⟩,
  ⟨4483617,4713017⟩,
  ⟨4483139,4712560⟩,
  ⟨4482662,4712104⟩,
  ⟨4482186,4711649⟩
]

theorem screenA118500Block00864_00896 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00864 screenA118500Boundary00896 screenA118500Rows00864_00896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 864 screenA118500Rows00864_00896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows00896_00928 : List CellEndpoint := [
  ⟨4481710,4711194⟩,
  ⟨4481234,4710739⟩,
  ⟨4480759,4710285⟩,
  ⟨4480285,4709831⟩,
  ⟨4479811,4709378⟩,
  ⟨4479337,4708926⟩,
  ⟨4478864,4708473⟩,
  ⟨4478392,4708021⟩,
  ⟨4477919,4707570⟩,
  ⟨4477448,4707119⟩,
  ⟨4476977,4706669⟩,
  ⟨4476506,4706219⟩,
  ⟨4476036,4705769⟩,
  ⟨4475566,4705320⟩,
  ⟨4475097,4704872⟩,
  ⟨4474628,4704423⟩,
  ⟨4474159,4703976⟩,
  ⟨4473691,4703528⟩,
  ⟨4473224,4703082⟩,
  ⟨4472757,4702635⟩,
  ⟨4472291,4702189⟩,
  ⟨4471825,4701744⟩,
  ⟨4471359,4701299⟩,
  ⟨4470894,4700854⟩,
  ⟨4470429,4700410⟩,
  ⟨4469965,4699966⟩,
  ⟨4469501,4699523⟩,
  ⟨4469038,4699080⟩,
  ⟨4468575,4698638⟩,
  ⟨4468113,4698196⟩,
  ⟨4467651,4697755⟩,
  ⟨4467190,4697314⟩
]

theorem screenA118500Block00896_00928 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00896 screenA118500Boundary00928 screenA118500Rows00896_00928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 896 screenA118500Rows00896_00928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows00928_00960 : List CellEndpoint := [
  ⟨4466729,4696873⟩,
  ⟨4466268,4696433⟩,
  ⟨4465808,4695993⟩,
  ⟨4465348,4695554⟩,
  ⟨4464889,4695115⟩,
  ⟨4464430,4694676⟩,
  ⟨4463972,4694238⟩,
  ⟨4463514,4693801⟩,
  ⟨4463057,4693364⟩,
  ⟨4462600,4692927⟩,
  ⟨4462143,4692491⟩,
  ⟨4461687,4692055⟩,
  ⟨4461232,4691619⟩,
  ⟨4460777,4691184⟩,
  ⟨4460322,4690750⟩,
  ⟨4459867,4690316⟩,
  ⟨4459414,4689882⟩,
  ⟨4458960,4689449⟩,
  ⟨4458507,4689016⟩,
  ⟨4458055,4688583⟩,
  ⟨4457603,4688151⟩,
  ⟨4457151,4687720⟩,
  ⟨4456700,4687288⟩,
  ⟨4456249,4686858⟩,
  ⟨4455798,4686427⟩,
  ⟨4455348,4685997⟩,
  ⟨4454899,4685568⟩,
  ⟨4454450,4685139⟩,
  ⟨4454001,4684710⟩,
  ⟨4453553,4684282⟩,
  ⟨4453105,4683854⟩,
  ⟨4452658,4683426⟩
]

theorem screenA118500Block00928_00960 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00928 screenA118500Boundary00960 screenA118500Rows00928_00960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 928 screenA118500Rows00928_00960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows00960_00992 : List CellEndpoint := [
  ⟨4452211,4682999⟩,
  ⟨4451764,4682572⟩,
  ⟨4451318,4682146⟩,
  ⟨4450872,4681720⟩,
  ⟨4450427,4681295⟩,
  ⟨4449982,4680870⟩,
  ⟨4449538,4680445⟩,
  ⟨4449094,4680021⟩,
  ⟨4448650,4679597⟩,
  ⟨4448207,4679174⟩,
  ⟨4447764,4678751⟩,
  ⟨4447322,4678328⟩,
  ⟨4446880,4677906⟩,
  ⟨4446438,4677484⟩,
  ⟨4445997,4677063⟩,
  ⟨4445557,4676642⟩,
  ⟨4445116,4676221⟩,
  ⟨4444676,4675801⟩,
  ⟨4444237,4675381⟩,
  ⟨4443798,4674961⟩,
  ⟨4443359,4674542⟩,
  ⟨4442921,4674124⟩,
  ⟨4442483,4673705⟩,
  ⟨4442046,4673287⟩,
  ⟨4441609,4672870⟩,
  ⟨4441172,4672453⟩,
  ⟨4440736,4672036⟩,
  ⟨4440300,4671620⟩,
  ⟨4439865,4671204⟩,
  ⟨4439430,4670788⟩,
  ⟨4438995,4670373⟩,
  ⟨4438561,4669958⟩
]

theorem screenA118500Block00960_00992 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00960 screenA118500Boundary00992 screenA118500Rows00960_00992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 960 screenA118500Rows00960_00992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows00992_01024 : List CellEndpoint := [
  ⟨4438127,4669544⟩,
  ⟨4437694,4669130⟩,
  ⟨4437261,4668716⟩,
  ⟨4436828,4668303⟩,
  ⟨4436396,4667890⟩,
  ⟨4435964,4667478⟩,
  ⟨4435532,4667066⟩,
  ⟨4435101,4666654⟩,
  ⟨4434671,4666243⟩,
  ⟨4434240,4665832⟩,
  ⟨4433811,4665421⟩,
  ⟨4433381,4665011⟩,
  ⟨4432952,4664601⟩,
  ⟨4432523,4664192⟩,
  ⟨4432095,4663782⟩,
  ⟨4431667,4663374⟩,
  ⟨4431239,4662965⟩,
  ⟨4430812,4662557⟩,
  ⟨4430386,4662150⟩,
  ⟨4429959,4661743⟩,
  ⟨4429533,4661336⟩,
  ⟨4429108,4660929⟩,
  ⟨4428682,4660523⟩,
  ⟨4428257,4660117⟩,
  ⟨4427833,4659712⟩,
  ⟨4427409,4659307⟩,
  ⟨4426985,4658902⟩,
  ⟨4426562,4658498⟩,
  ⟨4426139,4658094⟩,
  ⟨4425716,4657690⟩,
  ⟨4425294,4657287⟩,
  ⟨4424872,4656884⟩
]

theorem screenA118500Block00992_01024 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00992 screenA118500Boundary01024 screenA118500Rows00992_01024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 992 screenA118500Rows00992_01024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows00512_00576 : List CellEndpoint := screenA118500Rows00512_00544++screenA118500Rows00544_00576
theorem screenA118500Block00512_00576 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00512 screenA118500Boundary00576 screenA118500Rows00512_00576 :=
  screenA118500Block00512_00544.append screenA118500Block00544_00576

def screenA118500Rows00576_00640 : List CellEndpoint := screenA118500Rows00576_00608++screenA118500Rows00608_00640
theorem screenA118500Block00576_00640 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00576 screenA118500Boundary00640 screenA118500Rows00576_00640 :=
  screenA118500Block00576_00608.append screenA118500Block00608_00640

def screenA118500Rows00512_00640 : List CellEndpoint := screenA118500Rows00512_00576++screenA118500Rows00576_00640
theorem screenA118500Block00512_00640 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00512 screenA118500Boundary00640 screenA118500Rows00512_00640 :=
  screenA118500Block00512_00576.append screenA118500Block00576_00640

def screenA118500Rows00640_00704 : List CellEndpoint := screenA118500Rows00640_00672++screenA118500Rows00672_00704
theorem screenA118500Block00640_00704 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00640 screenA118500Boundary00704 screenA118500Rows00640_00704 :=
  screenA118500Block00640_00672.append screenA118500Block00672_00704

def screenA118500Rows00704_00768 : List CellEndpoint := screenA118500Rows00704_00736++screenA118500Rows00736_00768
theorem screenA118500Block00704_00768 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00704 screenA118500Boundary00768 screenA118500Rows00704_00768 :=
  screenA118500Block00704_00736.append screenA118500Block00736_00768

def screenA118500Rows00640_00768 : List CellEndpoint := screenA118500Rows00640_00704++screenA118500Rows00704_00768
theorem screenA118500Block00640_00768 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00640 screenA118500Boundary00768 screenA118500Rows00640_00768 :=
  screenA118500Block00640_00704.append screenA118500Block00704_00768

def screenA118500Rows00512_00768 : List CellEndpoint := screenA118500Rows00512_00640++screenA118500Rows00640_00768
theorem screenA118500Block00512_00768 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00512 screenA118500Boundary00768 screenA118500Rows00512_00768 :=
  screenA118500Block00512_00640.append screenA118500Block00640_00768

def screenA118500Rows00768_00832 : List CellEndpoint := screenA118500Rows00768_00800++screenA118500Rows00800_00832
theorem screenA118500Block00768_00832 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00768 screenA118500Boundary00832 screenA118500Rows00768_00832 :=
  screenA118500Block00768_00800.append screenA118500Block00800_00832

def screenA118500Rows00832_00896 : List CellEndpoint := screenA118500Rows00832_00864++screenA118500Rows00864_00896
theorem screenA118500Block00832_00896 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00832 screenA118500Boundary00896 screenA118500Rows00832_00896 :=
  screenA118500Block00832_00864.append screenA118500Block00864_00896

def screenA118500Rows00768_00896 : List CellEndpoint := screenA118500Rows00768_00832++screenA118500Rows00832_00896
theorem screenA118500Block00768_00896 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00768 screenA118500Boundary00896 screenA118500Rows00768_00896 :=
  screenA118500Block00768_00832.append screenA118500Block00832_00896

def screenA118500Rows00896_00960 : List CellEndpoint := screenA118500Rows00896_00928++screenA118500Rows00928_00960
theorem screenA118500Block00896_00960 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00896 screenA118500Boundary00960 screenA118500Rows00896_00960 :=
  screenA118500Block00896_00928.append screenA118500Block00928_00960

def screenA118500Rows00960_01024 : List CellEndpoint := screenA118500Rows00960_00992++screenA118500Rows00992_01024
theorem screenA118500Block00960_01024 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00960 screenA118500Boundary01024 screenA118500Rows00960_01024 :=
  screenA118500Block00960_00992.append screenA118500Block00992_01024

def screenA118500Rows00896_01024 : List CellEndpoint := screenA118500Rows00896_00960++screenA118500Rows00960_01024
theorem screenA118500Block00896_01024 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00896 screenA118500Boundary01024 screenA118500Rows00896_01024 :=
  screenA118500Block00896_00960.append screenA118500Block00960_01024

def screenA118500Rows00768_01024 : List CellEndpoint := screenA118500Rows00768_00896++screenA118500Rows00896_01024
theorem screenA118500Block00768_01024 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00768 screenA118500Boundary01024 screenA118500Rows00768_01024 :=
  screenA118500Block00768_00896.append screenA118500Block00896_01024

def screenA118500Rows00512_01024 : List CellEndpoint := screenA118500Rows00512_00768++screenA118500Rows00768_01024
theorem screenA118500Block00512_01024 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00512 screenA118500Boundary01024 screenA118500Rows00512_01024 :=
  screenA118500Block00512_00768.append screenA118500Block00768_01024

end V8.RealModel.ScreenGrid
