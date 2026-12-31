import V8Math.ScreenA104000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA104000Rows00512_00544 : List CellEndpoint := [
  ⟨4687331,4908229⟩,
  ⟨4686534,4907464⟩,
  ⟨4685738,4906699⟩,
  ⟨4684943,4905937⟩,
  ⟨4684150,4905175⟩,
  ⟨4683358,4904415⟩,
  ⟨4682568,4903656⟩,
  ⟨4681779,4902899⟩,
  ⟨4680991,4902143⟩,
  ⟨4680205,4901388⟩,
  ⟨4679420,4900635⟩,
  ⟨4678637,4899883⟩,
  ⟨4677855,4899132⟩,
  ⟨4677074,4898383⟩,
  ⟨4676295,4897635⟩,
  ⟨4675517,4896888⟩,
  ⟨4674740,4896143⟩,
  ⟨4673965,4895399⟩,
  ⟨4673191,4894656⟩,
  ⟨4672419,4893914⟩,
  ⟨4671647,4893174⟩,
  ⟨4670877,4892435⟩,
  ⟨4670109,4891698⟩,
  ⟨4669342,4890961⟩,
  ⟨4668576,4890226⟩,
  ⟨4667811,4889492⟩,
  ⟨4667048,4888760⟩,
  ⟨4666286,4888028⟩,
  ⟨4665525,4887298⟩,
  ⟨4664765,4886570⟩,
  ⟨4664007,4885842⟩,
  ⟨4663250,4885116⟩
]

theorem screenA104000Block00512_00544 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00512 screenA104000Boundary00544 screenA104000Rows00512_00544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 512 screenA104000Rows00512_00544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows00544_00576 : List CellEndpoint := [
  ⟨4662495,4884391⟩,
  ⟨4661740,4883667⟩,
  ⟨4660987,4882944⟩,
  ⟨4660235,4882223⟩,
  ⟨4659485,4881503⟩,
  ⟨4658736,4880784⟩,
  ⟨4657988,4880066⟩,
  ⟨4657241,4879349⟩,
  ⟨4656495,4878634⟩,
  ⟨4655751,4877920⟩,
  ⟨4655008,4877207⟩,
  ⟨4654266,4876495⟩,
  ⟨4653525,4875785⟩,
  ⟨4652786,4875075⟩,
  ⟨4652048,4874367⟩,
  ⟨4651311,4873660⟩,
  ⟨4650575,4872954⟩,
  ⟨4649840,4872249⟩,
  ⟨4649107,4871546⟩,
  ⟨4648375,4870843⟩,
  ⟨4647644,4870142⟩,
  ⟨4646914,4869442⟩,
  ⟨4646185,4868743⟩,
  ⟨4645458,4868045⟩,
  ⟨4644732,4867348⟩,
  ⟨4644006,4866653⟩,
  ⟨4643282,4865959⟩,
  ⟨4642560,4865265⟩,
  ⟨4641838,4864573⟩,
  ⟨4641118,4863882⟩,
  ⟨4640398,4863192⟩,
  ⟨4639680,4862503⟩
]

theorem screenA104000Block00544_00576 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00544 screenA104000Boundary00576 screenA104000Rows00544_00576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 544 screenA104000Rows00544_00576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows00576_00608 : List CellEndpoint := [
  ⟨4638963,4861816⟩,
  ⟨4638247,4861129⟩,
  ⟨4637532,4860443⟩,
  ⟨4636819,4859759⟩,
  ⟨4636106,4859076⟩,
  ⟨4635395,4858393⟩,
  ⟨4634685,4857712⟩,
  ⟨4633976,4857032⟩,
  ⟨4633268,4856353⟩,
  ⟨4632561,4855675⟩,
  ⟨4631855,4854998⟩,
  ⟨4631150,4854323⟩,
  ⟨4630447,4853648⟩,
  ⟨4629744,4852974⟩,
  ⟨4629043,4852302⟩,
  ⟨4628342,4851630⟩,
  ⟨4627643,4850959⟩,
  ⟨4626945,4850290⟩,
  ⟨4626248,4849622⟩,
  ⟨4625552,4848954⟩,
  ⟨4624857,4848288⟩,
  ⟨4624163,4847623⟩,
  ⟨4623470,4846958⟩,
  ⟨4622779,4846295⟩,
  ⟨4622088,4845633⟩,
  ⟨4621398,4844972⟩,
  ⟨4620710,4844311⟩,
  ⟨4620022,4843652⟩,
  ⟨4619336,4842994⟩,
  ⟨4618650,4842337⟩,
  ⟨4617966,4841681⟩,
  ⟨4617282,4841025⟩
]

theorem screenA104000Block00576_00608 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00576 screenA104000Boundary00608 screenA104000Rows00576_00608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 576 screenA104000Rows00576_00608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows00608_00640 : List CellEndpoint := [
  ⟨4616600,4840371⟩,
  ⟨4615919,4839718⟩,
  ⟨4615238,4839066⟩,
  ⟨4614559,4838415⟩,
  ⟨4613881,4837764⟩,
  ⟨4613204,4837115⟩,
  ⟨4612527,4836467⟩,
  ⟨4611852,4835820⟩,
  ⟨4611178,4835173⟩,
  ⟨4610505,4834528⟩,
  ⟨4609832,4833884⟩,
  ⟨4609161,4833240⟩,
  ⟨4608491,4832598⟩,
  ⟨4607822,4831956⟩,
  ⟨4607153,4831316⟩,
  ⟨4606486,4830676⟩,
  ⟨4605820,4830037⟩,
  ⟨4605155,4829400⟩,
  ⟨4604490,4828763⟩,
  ⟨4603827,4828127⟩,
  ⟨4603164,4827492⟩,
  ⟨4602503,4826858⟩,
  ⟨4601842,4826225⟩,
  ⟨4601183,4825593⟩,
  ⟨4600524,4824962⟩,
  ⟨4599867,4824332⟩,
  ⟨4599210,4823702⟩,
  ⟨4598554,4823074⟩,
  ⟨4597900,4822446⟩,
  ⟨4597246,4821820⟩,
  ⟨4596593,4821194⟩,
  ⟨4595941,4820569⟩
]

theorem screenA104000Block00608_00640 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00608 screenA104000Boundary00640 screenA104000Rows00608_00640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 608 screenA104000Rows00608_00640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows00640_00672 : List CellEndpoint := [
  ⟨4595290,4819945⟩,
  ⟨4594640,4819322⟩,
  ⟨4593990,4818700⟩,
  ⟨4593342,4818079⟩,
  ⟨4592695,4817459⟩,
  ⟨4592048,4816839⟩,
  ⟨4591403,4816221⟩,
  ⟨4590758,4815603⟩,
  ⟨4590115,4814986⟩,
  ⟨4589472,4814371⟩,
  ⟨4588830,4813755⟩,
  ⟨4588189,4813141⟩,
  ⟨4587549,4812528⟩,
  ⟨4586910,4811916⟩,
  ⟨4586272,4811304⟩,
  ⟨4585634,4810693⟩,
  ⟨4584998,4810084⟩,
  ⟨4584362,4809475⟩,
  ⟨4583727,4808867⟩,
  ⟨4583094,4808259⟩,
  ⟨4582461,4807653⟩,
  ⟨4581829,4807047⟩,
  ⟨4581197,4806443⟩,
  ⟨4580567,4805839⟩,
  ⟨4579938,4805236⟩,
  ⟨4579309,4804634⟩,
  ⟨4578681,4804032⟩,
  ⟨4578054,4803432⟩,
  ⟨4577428,4802832⟩,
  ⟨4576803,4802233⟩,
  ⟨4576179,4801635⟩,
  ⟨4575555,4801038⟩
]

theorem screenA104000Block00640_00672 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00640 screenA104000Boundary00672 screenA104000Rows00640_00672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 640 screenA104000Rows00640_00672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows00672_00704 : List CellEndpoint := [
  ⟨4574933,4800441⟩,
  ⟨4574311,4799846⟩,
  ⟨4573690,4799251⟩,
  ⟨4573070,4798657⟩,
  ⟨4572451,4798064⟩,
  ⟨4571833,4797472⟩,
  ⟨4571215,4796880⟩,
  ⟨4570598,4796289⟩,
  ⟨4569982,4795699⟩,
  ⟨4569367,4795110⟩,
  ⟨4568753,4794522⟩,
  ⟨4568140,4793935⟩,
  ⟨4567527,4793348⟩,
  ⟨4566915,4792762⟩,
  ⟨4566304,4792177⟩,
  ⟨4565694,4791592⟩,
  ⟨4565085,4791009⟩,
  ⟨4564476,4790426⟩,
  ⟨4563868,4789844⟩,
  ⟨4563262,4789263⟩,
  ⟨4562655,4788682⟩,
  ⟨4562050,4788102⟩,
  ⟨4561446,4787524⟩,
  ⟨4560842,4786945⟩,
  ⟨4560239,4786368⟩,
  ⟨4559637,4785791⟩,
  ⟨4559035,4785216⟩,
  ⟨4558435,4784640⟩,
  ⟨4557835,4784066⟩,
  ⟨4557236,4783492⟩,
  ⟨4556638,4782920⟩,
  ⟨4556040,4782348⟩
]

theorem screenA104000Block00672_00704 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00672 screenA104000Boundary00704 screenA104000Rows00672_00704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 672 screenA104000Rows00672_00704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows00704_00736 : List CellEndpoint := [
  ⟨4555444,4781776⟩,
  ⟨4554848,4781206⟩,
  ⟨4554253,4780636⟩,
  ⟨4553658,4780067⟩,
  ⟨4553065,4779498⟩,
  ⟨4552472,4778931⟩,
  ⟨4551880,4778364⟩,
  ⟨4551289,4777798⟩,
  ⟨4550698,4777232⟩,
  ⟨4550108,4776668⟩,
  ⟨4549519,4776104⟩,
  ⟨4548931,4775540⟩,
  ⟨4548343,4774978⟩,
  ⟨4547757,4774416⟩,
  ⟨4547171,4773855⟩,
  ⟨4546585,4773295⟩,
  ⟨4546001,4772735⟩,
  ⟨4545417,4772176⟩,
  ⟨4544834,4771618⟩,
  ⟨4544252,4771061⟩,
  ⟨4543670,4770504⟩,
  ⟨4543089,4769948⟩,
  ⟨4542509,4769393⟩,
  ⟨4541930,4768838⟩,
  ⟨4541351,4768284⟩,
  ⟨4540773,4767731⟩,
  ⟨4540196,4767178⟩,
  ⟨4539620,4766626⟩,
  ⟨4539044,4766075⟩,
  ⟨4538469,4765525⟩,
  ⟨4537894,4764975⟩,
  ⟨4537321,4764426⟩
]

theorem screenA104000Block00704_00736 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00704 screenA104000Boundary00736 screenA104000Rows00704_00736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 704 screenA104000Rows00704_00736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows00736_00768 : List CellEndpoint := [
  ⟨4536748,4763878⟩,
  ⟨4536176,4763330⟩,
  ⟨4535604,4762783⟩,
  ⟨4535033,4762237⟩,
  ⟨4534463,4761691⟩,
  ⟨4533894,4761146⟩,
  ⟨4533325,4760602⟩,
  ⟨4532757,4760058⟩,
  ⟨4532190,4759515⟩,
  ⟨4531623,4758973⟩,
  ⟨4531057,4758431⟩,
  ⟨4530492,4757890⟩,
  ⟨4529928,4757350⟩,
  ⟨4529364,4756810⟩,
  ⟨4528801,4756271⟩,
  ⟨4528238,4755733⟩,
  ⟨4527677,4755196⟩,
  ⟨4527116,4754659⟩,
  ⟨4526555,4754122⟩,
  ⟨4525995,4753587⟩,
  ⟨4525436,4753052⟩,
  ⟨4524878,4752517⟩,
  ⟨4524320,4751984⟩,
  ⟨4523763,4751451⟩,
  ⟨4523207,4750918⟩,
  ⟨4522651,4750387⟩,
  ⟨4522096,4749855⟩,
  ⟨4521542,4749325⟩,
  ⟨4520988,4748795⟩,
  ⟨4520435,4748266⟩,
  ⟨4519883,4747737⟩,
  ⟨4519331,4747209⟩
]

theorem screenA104000Block00736_00768 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00736 screenA104000Boundary00768 screenA104000Rows00736_00768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 736 screenA104000Rows00736_00768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows00768_00800 : List CellEndpoint := [
  ⟨4518780,4746682⟩,
  ⟨4518230,4746156⟩,
  ⟨4517680,4745630⟩,
  ⟨4517131,4745104⟩,
  ⟨4516582,4744579⟩,
  ⟨4516034,4744055⟩,
  ⟨4515487,4743532⟩,
  ⟨4514941,4743009⟩,
  ⟨4514395,4742487⟩,
  ⟨4513850,4741965⟩,
  ⟨4513305,4741444⟩,
  ⟨4512761,4740923⟩,
  ⟨4512218,4740404⟩,
  ⟨4511675,4739884⟩,
  ⟨4511133,4739366⟩,
  ⟨4510592,4738848⟩,
  ⟨4510051,4738331⟩,
  ⟨4509511,4737814⟩,
  ⟨4508971,4737298⟩,
  ⟨4508432,4736782⟩,
  ⟨4507894,4736267⟩,
  ⟨4507356,4735753⟩,
  ⟨4506819,4735239⟩,
  ⟨4506283,4734726⟩,
  ⟨4505747,4734213⟩,
  ⟨4505212,4733702⟩,
  ⟨4504677,4733190⟩,
  ⟨4504143,4732679⟩,
  ⟨4503610,4732169⟩,
  ⟨4503077,4731660⟩,
  ⟨4502545,4731151⟩,
  ⟨4502014,4730642⟩
]

theorem screenA104000Block00768_00800 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00768 screenA104000Boundary00800 screenA104000Rows00768_00800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 768 screenA104000Rows00768_00800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows00800_00832 : List CellEndpoint := [
  ⟨4501483,4730134⟩,
  ⟨4500952,4729627⟩,
  ⟨4500423,4729121⟩,
  ⟨4499894,4728615⟩,
  ⟨4499365,4728109⟩,
  ⟨4498837,4727604⟩,
  ⟨4498310,4727100⟩,
  ⟨4497783,4726596⟩,
  ⟨4497257,4726093⟩,
  ⟨4496732,4725590⟩,
  ⟨4496207,4725088⟩,
  ⟨4495682,4724587⟩,
  ⟨4495159,4724086⟩,
  ⟨4494636,4723585⟩,
  ⟨4494113,4723086⟩,
  ⟨4493591,4722587⟩,
  ⟨4493070,4722088⟩,
  ⟨4492549,4721590⟩,
  ⟨4492029,4721092⟩,
  ⟨4491509,4720595⟩,
  ⟨4490990,4720099⟩,
  ⟨4490471,4719603⟩,
  ⟨4489953,4719108⟩,
  ⟨4489436,4718613⟩,
  ⟨4488919,4718119⟩,
  ⟨4488403,4717625⟩,
  ⟨4487887,4717132⟩,
  ⟨4487372,4716640⟩,
  ⟨4486858,4716148⟩,
  ⟨4486344,4715656⟩,
  ⟨4485831,4715165⟩,
  ⟨4485318,4714675⟩
]

theorem screenA104000Block00800_00832 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00800 screenA104000Boundary00832 screenA104000Rows00800_00832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 800 screenA104000Rows00800_00832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows00832_00864 : List CellEndpoint := [
  ⟨4484806,4714185⟩,
  ⟨4484294,4713696⟩,
  ⟨4483783,4713207⟩,
  ⟨4483272,4712719⟩,
  ⟨4482762,4712231⟩,
  ⟨4482253,4711744⟩,
  ⟨4481744,4711258⟩,
  ⟨4481235,4710772⟩,
  ⟨4480728,4710286⟩,
  ⟨4480220,4709801⟩,
  ⟨4479714,4709317⟩,
  ⟨4479208,4708833⟩,
  ⟨4478702,4708349⟩,
  ⟨4478197,4707867⟩,
  ⟨4477692,4707384⟩,
  ⟨4477188,4706902⟩,
  ⟨4476685,4706421⟩,
  ⟨4476182,4705940⟩,
  ⟨4475680,4705460⟩,
  ⟨4475178,4704980⟩,
  ⟨4474677,4704501⟩,
  ⟨4474176,4704022⟩,
  ⟨4473676,4703544⟩,
  ⟨4473176,4703067⟩,
  ⟨4472677,4702589⟩,
  ⟨4472178,4702113⟩,
  ⟨4471680,4701637⟩,
  ⟨4471183,4701161⟩,
  ⟨4470686,4700686⟩,
  ⟨4470189,4700211⟩,
  ⟨4469693,4699737⟩,
  ⟨4469198,4699264⟩
]

theorem screenA104000Block00832_00864 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00832 screenA104000Boundary00864 screenA104000Rows00832_00864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 832 screenA104000Rows00832_00864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows00864_00896 : List CellEndpoint := [
  ⟨4468703,4698791⟩,
  ⟨4468209,4698318⟩,
  ⟨4467715,4697846⟩,
  ⟨4467221,4697374⟩,
  ⟨4466729,4696903⟩,
  ⟨4466236,4696433⟩,
  ⟨4465744,4695963⟩,
  ⟨4465253,4695493⟩,
  ⟨4464762,4695024⟩,
  ⟨4464272,4694555⟩,
  ⟨4463782,4694087⟩,
  ⟨4463293,4693620⟩,
  ⟨4462804,4693153⟩,
  ⟨4462316,4692686⟩,
  ⟨4461828,4692220⟩,
  ⟨4461341,4691754⟩,
  ⟨4460854,4691289⟩,
  ⟨4460368,4690824⟩,
  ⟨4459883,4690360⟩,
  ⟨4459397,4689896⟩,
  ⟨4458913,4689433⟩,
  ⟨4458428,4688970⟩,
  ⟨4457945,4688508⟩,
  ⟨4457462,4688046⟩,
  ⟨4456979,4687585⟩,
  ⟨4456497,4687124⟩,
  ⟨4456015,4686664⟩,
  ⟨4455534,4686204⟩,
  ⟨4455053,4685745⟩,
  ⟨4454573,4685286⟩,
  ⟨4454093,4684827⟩,
  ⟨4453614,4684369⟩
]

theorem screenA104000Block00864_00896 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00864 screenA104000Boundary00896 screenA104000Rows00864_00896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 864 screenA104000Rows00864_00896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows00896_00928 : List CellEndpoint := [
  ⟨4453135,4683912⟩,
  ⟨4452657,4683455⟩,
  ⟨4452179,4682998⟩,
  ⟨4451701,4682542⟩,
  ⟨4451225,4682086⟩,
  ⟨4450748,4681631⟩,
  ⟨4450272,4681176⟩,
  ⟨4449797,4680722⟩,
  ⟨4449322,4680268⟩,
  ⟨4448848,4679815⟩,
  ⟨4448374,4679362⟩,
  ⟨4447900,4678910⟩,
  ⟨4447427,4678458⟩,
  ⟨4446955,4678006⟩,
  ⟨4446483,4677555⟩,
  ⟨4446011,4677105⟩,
  ⟨4445540,4676655⟩,
  ⟨4445069,4676205⟩,
  ⟨4444599,4675756⟩,
  ⟨4444129,4675307⟩,
  ⟨4443660,4674859⟩,
  ⟨4443191,4674411⟩,
  ⟨4442723,4673963⟩,
  ⟨4442255,4673516⟩,
  ⟨4441788,4673070⟩,
  ⟨4441321,4672624⟩,
  ⟨4440854,4672178⟩,
  ⟨4440388,4671733⟩,
  ⟨4439923,4671288⟩,
  ⟨4439458,4670844⟩,
  ⟨4438993,4670400⟩,
  ⟨4438529,4669956⟩
]

theorem screenA104000Block00896_00928 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00896 screenA104000Boundary00928 screenA104000Rows00896_00928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 896 screenA104000Rows00896_00928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows00928_00960 : List CellEndpoint := [
  ⟨4438065,4669513⟩,
  ⟨4437602,4669071⟩,
  ⟨4437139,4668629⟩,
  ⟨4436677,4668187⟩,
  ⟨4436215,4667746⟩,
  ⟨4435753,4667305⟩,
  ⟨4435292,4666865⟩,
  ⟨4434832,4666425⟩,
  ⟨4434372,4665985⟩,
  ⟨4433912,4665546⟩,
  ⟨4433453,4665108⟩,
  ⟨4432994,4664669⟩,
  ⟨4432536,4664232⟩,
  ⟨4432078,4663794⟩,
  ⟨4431620,4663357⟩,
  ⟨4431163,4662921⟩,
  ⟨4430707,4662485⟩,
  ⟨4430251,4662049⟩,
  ⟨4429795,4661614⟩,
  ⟨4429340,4661179⟩,
  ⟨4428885,4660744⟩,
  ⟨4428430,4660311⟩,
  ⟨4427976,4659877⟩,
  ⟨4427523,4659444⟩,
  ⟨4427070,4659011⟩,
  ⟨4426617,4658579⟩,
  ⟨4426165,4658147⟩,
  ⟨4425713,4657715⟩,
  ⟨4425262,4657284⟩,
  ⟨4424811,4656854⟩,
  ⟨4424361,4656424⟩,
  ⟨4423910,4655994⟩
]

theorem screenA104000Block00928_00960 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00928 screenA104000Boundary00960 screenA104000Rows00928_00960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 928 screenA104000Rows00928_00960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows00960_00992 : List CellEndpoint := [
  ⟨4423461,4655564⟩,
  ⟨4423012,4655135⟩,
  ⟨4422563,4654707⟩,
  ⟨4422115,4654279⟩,
  ⟨4421667,4653851⟩,
  ⟨4421219,4653423⟩,
  ⟨4420772,4652996⟩,
  ⟨4420325,4652570⟩,
  ⟨4419879,4652144⟩,
  ⟨4419433,4651718⟩,
  ⟨4418988,4651293⟩,
  ⟨4418543,4650868⟩,
  ⟨4418098,4650443⟩,
  ⟨4417654,4650019⟩,
  ⟨4417210,4649595⟩,
  ⟨4416767,4649172⟩,
  ⟨4416324,4648749⟩,
  ⟨4415882,4648327⟩,
  ⟨4415439,4647904⟩,
  ⟨4414998,4647483⟩,
  ⟨4414557,4647061⟩,
  ⟨4414116,4646640⟩,
  ⟨4413675,4646220⟩,
  ⟨4413235,4645800⟩,
  ⟨4412796,4645380⟩,
  ⟨4412356,4644961⟩,
  ⟨4411917,4644542⟩,
  ⟨4411479,4644123⟩,
  ⟨4411041,4643705⟩,
  ⟨4410603,4643287⟩,
  ⟨4410166,4642869⟩,
  ⟨4409729,4642452⟩
]

theorem screenA104000Block00960_00992 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00960 screenA104000Boundary00992 screenA104000Rows00960_00992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 960 screenA104000Rows00960_00992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows00992_01024 : List CellEndpoint := [
  ⟨4409293,4642036⟩,
  ⟨4408857,4641619⟩,
  ⟨4408421,4641204⟩,
  ⟨4407986,4640788⟩,
  ⟨4407551,4640373⟩,
  ⟨4407117,4639958⟩,
  ⟨4406683,4639544⟩,
  ⟨4406249,4639130⟩,
  ⟨4405816,4638716⟩,
  ⟨4405383,4638303⟩,
  ⟨4404951,4637890⟩,
  ⟨4404519,4637478⟩,
  ⟨4404087,4637066⟩,
  ⟨4403656,4636654⟩,
  ⟨4403225,4636243⟩,
  ⟨4402794,4635832⟩,
  ⟨4402364,4635421⟩,
  ⟨4401934,4635011⟩,
  ⟨4401505,4634601⟩,
  ⟨4401076,4634191⟩,
  ⟨4400648,4633782⟩,
  ⟨4400219,4633374⟩,
  ⟨4399792,4632965⟩,
  ⟨4399364,4632557⟩,
  ⟨4398937,4632150⟩,
  ⟨4398510,4631742⟩,
  ⟨4398084,4631336⟩,
  ⟨4397658,4630929⟩,
  ⟨4397233,4630523⟩,
  ⟨4396808,4630117⟩,
  ⟨4396383,4629712⟩,
  ⟨4395958,4629307⟩
]

theorem screenA104000Block00992_01024 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00992 screenA104000Boundary01024 screenA104000Rows00992_01024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 992 screenA104000Rows00992_01024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows00512_00576 : List CellEndpoint := screenA104000Rows00512_00544++screenA104000Rows00544_00576
theorem screenA104000Block00512_00576 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00512 screenA104000Boundary00576 screenA104000Rows00512_00576 :=
  screenA104000Block00512_00544.append screenA104000Block00544_00576

def screenA104000Rows00576_00640 : List CellEndpoint := screenA104000Rows00576_00608++screenA104000Rows00608_00640
theorem screenA104000Block00576_00640 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00576 screenA104000Boundary00640 screenA104000Rows00576_00640 :=
  screenA104000Block00576_00608.append screenA104000Block00608_00640

def screenA104000Rows00512_00640 : List CellEndpoint := screenA104000Rows00512_00576++screenA104000Rows00576_00640
theorem screenA104000Block00512_00640 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00512 screenA104000Boundary00640 screenA104000Rows00512_00640 :=
  screenA104000Block00512_00576.append screenA104000Block00576_00640

def screenA104000Rows00640_00704 : List CellEndpoint := screenA104000Rows00640_00672++screenA104000Rows00672_00704
theorem screenA104000Block00640_00704 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00640 screenA104000Boundary00704 screenA104000Rows00640_00704 :=
  screenA104000Block00640_00672.append screenA104000Block00672_00704

def screenA104000Rows00704_00768 : List CellEndpoint := screenA104000Rows00704_00736++screenA104000Rows00736_00768
theorem screenA104000Block00704_00768 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00704 screenA104000Boundary00768 screenA104000Rows00704_00768 :=
  screenA104000Block00704_00736.append screenA104000Block00736_00768

def screenA104000Rows00640_00768 : List CellEndpoint := screenA104000Rows00640_00704++screenA104000Rows00704_00768
theorem screenA104000Block00640_00768 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00640 screenA104000Boundary00768 screenA104000Rows00640_00768 :=
  screenA104000Block00640_00704.append screenA104000Block00704_00768

def screenA104000Rows00512_00768 : List CellEndpoint := screenA104000Rows00512_00640++screenA104000Rows00640_00768
theorem screenA104000Block00512_00768 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00512 screenA104000Boundary00768 screenA104000Rows00512_00768 :=
  screenA104000Block00512_00640.append screenA104000Block00640_00768

def screenA104000Rows00768_00832 : List CellEndpoint := screenA104000Rows00768_00800++screenA104000Rows00800_00832
theorem screenA104000Block00768_00832 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00768 screenA104000Boundary00832 screenA104000Rows00768_00832 :=
  screenA104000Block00768_00800.append screenA104000Block00800_00832

def screenA104000Rows00832_00896 : List CellEndpoint := screenA104000Rows00832_00864++screenA104000Rows00864_00896
theorem screenA104000Block00832_00896 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00832 screenA104000Boundary00896 screenA104000Rows00832_00896 :=
  screenA104000Block00832_00864.append screenA104000Block00864_00896

def screenA104000Rows00768_00896 : List CellEndpoint := screenA104000Rows00768_00832++screenA104000Rows00832_00896
theorem screenA104000Block00768_00896 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00768 screenA104000Boundary00896 screenA104000Rows00768_00896 :=
  screenA104000Block00768_00832.append screenA104000Block00832_00896

def screenA104000Rows00896_00960 : List CellEndpoint := screenA104000Rows00896_00928++screenA104000Rows00928_00960
theorem screenA104000Block00896_00960 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00896 screenA104000Boundary00960 screenA104000Rows00896_00960 :=
  screenA104000Block00896_00928.append screenA104000Block00928_00960

def screenA104000Rows00960_01024 : List CellEndpoint := screenA104000Rows00960_00992++screenA104000Rows00992_01024
theorem screenA104000Block00960_01024 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00960 screenA104000Boundary01024 screenA104000Rows00960_01024 :=
  screenA104000Block00960_00992.append screenA104000Block00992_01024

def screenA104000Rows00896_01024 : List CellEndpoint := screenA104000Rows00896_00960++screenA104000Rows00960_01024
theorem screenA104000Block00896_01024 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00896 screenA104000Boundary01024 screenA104000Rows00896_01024 :=
  screenA104000Block00896_00960.append screenA104000Block00960_01024

def screenA104000Rows00768_01024 : List CellEndpoint := screenA104000Rows00768_00896++screenA104000Rows00896_01024
theorem screenA104000Block00768_01024 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00768 screenA104000Boundary01024 screenA104000Rows00768_01024 :=
  screenA104000Block00768_00896.append screenA104000Block00896_01024

def screenA104000Rows00512_01024 : List CellEndpoint := screenA104000Rows00512_00768++screenA104000Rows00768_01024
theorem screenA104000Block00512_01024 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00512 screenA104000Boundary01024 screenA104000Rows00512_01024 :=
  screenA104000Block00512_00768.append screenA104000Block00768_01024

end V8.RealModel.ScreenGrid
