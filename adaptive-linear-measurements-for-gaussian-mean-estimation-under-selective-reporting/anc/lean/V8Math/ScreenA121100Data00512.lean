import V8Math.ScreenA121100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA121100Rows00512_00544 : List CellEndpoint := [
  ⟨4721417,4940898⟩,
  ⟨4720625,4940137⟩,
  ⟨4719834,4939378⟩,
  ⟨4719045,4938620⟩,
  ⟨4718257,4937863⟩,
  ⟨4717470,4937107⟩,
  ⟨4716685,4936353⟩,
  ⟨4715902,4935601⟩,
  ⟨4715119,4934849⟩,
  ⟨4714338,4934099⟩,
  ⟨4713559,4933351⟩,
  ⟨4712781,4932603⟩,
  ⟨4712004,4931857⟩,
  ⟨4711228,4931112⟩,
  ⟨4710454,4930369⟩,
  ⟨4709682,4929627⟩,
  ⟨4708910,4928886⟩,
  ⟨4708140,4928147⟩,
  ⟨4707371,4927408⟩,
  ⟨4706604,4926672⟩,
  ⟨4705838,4925936⟩,
  ⟨4705073,4925202⟩,
  ⟨4704310,4924468⟩,
  ⟨4703548,4923737⟩,
  ⟨4702787,4923006⟩,
  ⟨4702027,4922277⟩,
  ⟨4701269,4921549⟩,
  ⟨4700512,4920822⟩,
  ⟨4699757,4920097⟩,
  ⟨4699002,4919372⟩,
  ⟨4698249,4918649⟩,
  ⟨4697497,4917927⟩
]

theorem screenA121100Block00512_00544 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00512 screenA121100Boundary00544 screenA121100Rows00512_00544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 512 screenA121100Rows00512_00544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows00544_00576 : List CellEndpoint := [
  ⟨4696747,4917207⟩,
  ⟨4695998,4916487⟩,
  ⟨4695250,4915769⟩,
  ⟨4694503,4915052⟩,
  ⟨4693757,4914337⟩,
  ⟨4693013,4913622⟩,
  ⟨4692270,4912909⟩,
  ⟨4691528,4912197⟩,
  ⟨4690788,4911486⟩,
  ⟨4690049,4910776⟩,
  ⟨4689310,4910068⟩,
  ⟨4688574,4909360⟩,
  ⟨4687838,4908654⟩,
  ⟨4687104,4907949⟩,
  ⟨4686370,4907245⟩,
  ⟨4685638,4906543⟩,
  ⟨4684908,4905841⟩,
  ⟨4684178,4905141⟩,
  ⟨4683450,4904442⟩,
  ⟨4682722,4903744⟩,
  ⟨4681996,4903047⟩,
  ⟨4681271,4902351⟩,
  ⟨4680548,4901657⟩,
  ⟨4679825,4900963⟩,
  ⟨4679104,4900271⟩,
  ⟨4678384,4899580⟩,
  ⟨4677665,4898890⟩,
  ⟨4676947,4898201⟩,
  ⟨4676230,4897513⟩,
  ⟨4675514,4896826⟩,
  ⟨4674800,4896140⟩,
  ⟨4674087,4895456⟩
]

theorem screenA121100Block00544_00576 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00544 screenA121100Boundary00576 screenA121100Rows00544_00576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 544 screenA121100Rows00544_00576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows00576_00608 : List CellEndpoint := [
  ⟨4673375,4894772⟩,
  ⟨4672664,4894090⟩,
  ⟨4671954,4893409⟩,
  ⟨4671245,4892729⟩,
  ⟨4670537,4892050⟩,
  ⟨4669831,4891372⟩,
  ⟨4669125,4890695⟩,
  ⟨4668421,4890019⟩,
  ⟨4667718,4889344⟩,
  ⟨4667016,4888671⟩,
  ⟨4666315,4887998⟩,
  ⟨4665615,4887326⟩,
  ⟨4664916,4886656⟩,
  ⟨4664219,4885987⟩,
  ⟨4663522,4885318⟩,
  ⟨4662826,4884651⟩,
  ⟨4662132,4883985⟩,
  ⟨4661439,4883319⟩,
  ⟨4660746,4882655⟩,
  ⟨4660055,4881992⟩,
  ⟨4659365,4881330⟩,
  ⟨4658676,4880669⟩,
  ⟨4657988,4880008⟩,
  ⟨4657301,4879349⟩,
  ⟨4656615,4878691⟩,
  ⟨4655930,4878034⟩,
  ⟨4655246,4877378⟩,
  ⟨4654563,4876723⟩,
  ⟨4653881,4876069⟩,
  ⟨4653201,4875416⟩,
  ⟨4652521,4874764⟩,
  ⟨4651842,4874113⟩
]

theorem screenA121100Block00576_00608 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00576 screenA121100Boundary00608 screenA121100Rows00576_00608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 576 screenA121100Rows00576_00608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows00608_00640 : List CellEndpoint := [
  ⟨4651164,4873463⟩,
  ⟨4650488,4872814⟩,
  ⟨4649812,4872166⟩,
  ⟨4649138,4871519⟩,
  ⟨4648464,4870873⟩,
  ⟨4647791,4870228⟩,
  ⟨4647120,4869583⟩,
  ⟨4646449,4868940⟩,
  ⟨4645780,4868298⟩,
  ⟨4645111,4867657⟩,
  ⟨4644443,4867016⟩,
  ⟨4643777,4866377⟩,
  ⟨4643111,4865739⟩,
  ⟨4642446,4865101⟩,
  ⟨4641783,4864465⟩,
  ⟨4641120,4863829⟩,
  ⟨4640458,4863194⟩,
  ⟨4639798,4862561⟩,
  ⟨4639138,4861928⟩,
  ⟨4638479,4861296⟩,
  ⟨4637821,4860665⟩,
  ⟨4637164,4860035⟩,
  ⟨4636508,4859406⟩,
  ⟨4635853,4858778⟩,
  ⟨4635199,4858151⟩,
  ⟨4634546,4857525⟩,
  ⟨4633894,4856900⟩,
  ⟨4633243,4856275⟩,
  ⟨4632593,4855652⟩,
  ⟨4631943,4855029⟩,
  ⟨4631295,4854407⟩,
  ⟨4630648,4853786⟩
]

theorem screenA121100Block00608_00640 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00608 screenA121100Boundary00640 screenA121100Rows00608_00640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 608 screenA121100Rows00608_00640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows00640_00672 : List CellEndpoint := [
  ⟨4630001,4853166⟩,
  ⟨4629355,4852547⟩,
  ⟨4628711,4851929⟩,
  ⟨4628067,4851312⟩,
  ⟨4627424,4850696⟩,
  ⟨4626782,4850080⟩,
  ⟨4626141,4849466⟩,
  ⟨4625501,4848852⟩,
  ⟨4624862,4848239⟩,
  ⟨4624223,4847627⟩,
  ⟨4623586,4847016⟩,
  ⟨4622950,4846406⟩,
  ⟨4622314,4845796⟩,
  ⟨4621679,4845188⟩,
  ⟨4621045,4844580⟩,
  ⟨4620412,4843973⟩,
  ⟨4619780,4843368⟩,
  ⟨4619149,4842762⟩,
  ⟨4618519,4842158⟩,
  ⟨4617889,4841555⟩,
  ⟨4617261,4840952⟩,
  ⟨4616633,4840351⟩,
  ⟨4616006,4839750⟩,
  ⟨4615380,4839150⟩,
  ⟨4614755,4838551⟩,
  ⟨4614131,4837952⟩,
  ⟨4613508,4837355⟩,
  ⟨4612885,4836758⟩,
  ⟨4612264,4836162⟩,
  ⟨4611643,4835567⟩,
  ⟨4611023,4834973⟩,
  ⟨4610404,4834380⟩
]

theorem screenA121100Block00640_00672 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00640 screenA121100Boundary00672 screenA121100Rows00640_00672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 640 screenA121100Rows00640_00672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows00672_00704 : List CellEndpoint := [
  ⟨4609786,4833787⟩,
  ⟨4609168,4833195⟩,
  ⟨4608551,4832604⟩,
  ⟨4607936,4832014⟩,
  ⟨4607321,4831425⟩,
  ⟨4606707,4830836⟩,
  ⟨4606094,4830249⟩,
  ⟨4605481,4829662⟩,
  ⟨4604870,4829075⟩,
  ⟨4604259,4828490⟩,
  ⟨4603649,4827906⟩,
  ⟨4603040,4827322⟩,
  ⟨4602431,4826739⟩,
  ⟨4601824,4826157⟩,
  ⟨4601217,4825575⟩,
  ⟨4600611,4824995⟩,
  ⟨4600006,4824415⟩,
  ⟨4599402,4823836⟩,
  ⟨4598798,4823257⟩,
  ⟨4598196,4822680⟩,
  ⟨4597594,4822103⟩,
  ⟨4596993,4821527⟩,
  ⟨4596393,4820952⟩,
  ⟨4595793,4820378⟩,
  ⟨4595194,4819804⟩,
  ⟨4594596,4819231⟩,
  ⟨4593999,4818659⟩,
  ⟨4593403,4818087⟩,
  ⟨4592807,4817517⟩,
  ⟨4592213,4816947⟩,
  ⟨4591618,4816378⟩,
  ⟨4591025,4815809⟩
]

theorem screenA121100Block00672_00704 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00672 screenA121100Boundary00704 screenA121100Rows00672_00704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 672 screenA121100Rows00672_00704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows00704_00736 : List CellEndpoint := [
  ⟨4590433,4815242⟩,
  ⟨4589841,4814675⟩,
  ⟨4589250,4814109⟩,
  ⟨4588660,4813543⟩,
  ⟨4588071,4812979⟩,
  ⟨4587482,4812415⟩,
  ⟨4586894,4811851⟩,
  ⟨4586307,4811289⟩,
  ⟨4585721,4810727⟩,
  ⟨4585135,4810166⟩,
  ⟨4584550,4809606⟩,
  ⟨4583966,4809046⟩,
  ⟨4583383,4808487⟩,
  ⟨4582800,4807929⟩,
  ⟨4582218,4807372⟩,
  ⟨4581637,4806815⟩,
  ⟨4581056,4806259⟩,
  ⟨4580477,4805704⟩,
  ⟨4579898,4805149⟩,
  ⟨4579320,4804595⟩,
  ⟨4578742,4804042⟩,
  ⟨4578165,4803490⟩,
  ⟨4577589,4802938⟩,
  ⟨4577014,4802387⟩,
  ⟨4576439,4801837⟩,
  ⟨4575866,4801287⟩,
  ⟨4575293,4800738⟩,
  ⟨4574720,4800190⟩,
  ⟨4574148,4799642⟩,
  ⟨4573577,4799095⟩,
  ⟨4573007,4798549⟩,
  ⟨4572438,4798004⟩
]

theorem screenA121100Block00704_00736 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00704 screenA121100Boundary00736 screenA121100Rows00704_00736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 704 screenA121100Rows00704_00736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows00736_00768 : List CellEndpoint := [
  ⟨4571869,4797459⟩,
  ⟨4571301,4796915⟩,
  ⟨4570733,4796371⟩,
  ⟨4570166,4795829⟩,
  ⟨4569600,4795286⟩,
  ⟨4569035,4794745⟩,
  ⟨4568470,4794204⟩,
  ⟨4567906,4793664⟩,
  ⟨4567343,4793125⟩,
  ⟨4566781,4792586⟩,
  ⟨4566219,4792048⟩,
  ⟨4565658,4791511⟩,
  ⟨4565097,4790974⟩,
  ⟨4564537,4790438⟩,
  ⟨4563978,4789902⟩,
  ⟨4563420,4789367⟩,
  ⟨4562862,4788833⟩,
  ⟨4562305,4788300⟩,
  ⟨4561748,4787767⟩,
  ⟨4561193,4787235⟩,
  ⟨4560638,4786703⟩,
  ⟨4560083,4786173⟩,
  ⟨4559529,4785642⟩,
  ⟨4558976,4785113⟩,
  ⟨4558424,4784584⟩,
  ⟨4557872,4784056⟩,
  ⟨4557321,4783528⟩,
  ⟨4556771,4783001⟩,
  ⟨4556221,4782475⟩,
  ⟨4555672,4781949⟩,
  ⟨4555123,4781424⟩,
  ⟨4554576,4780899⟩
]

theorem screenA121100Block00736_00768 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00736 screenA121100Boundary00768 screenA121100Rows00736_00768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 736 screenA121100Rows00736_00768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows00768_00800 : List CellEndpoint := [
  ⟨4554028,4780375⟩,
  ⟨4553482,4779852⟩,
  ⟨4552936,4779330⟩,
  ⟨4552391,4778808⟩,
  ⟨4551846,4778286⟩,
  ⟨4551303,4777766⟩,
  ⟨4550759,4777246⟩,
  ⟨4550217,4776726⟩,
  ⟨4549675,4776207⟩,
  ⟨4549133,4775689⟩,
  ⟨4548593,4775171⟩,
  ⟨4548053,4774654⟩,
  ⟨4547513,4774138⟩,
  ⟨4546974,4773622⟩,
  ⟨4546436,4773107⟩,
  ⟨4545899,4772593⟩,
  ⟨4545362,4772079⟩,
  ⟨4544825,4771565⟩,
  ⟨4544290,4771052⟩,
  ⟨4543755,4770540⟩,
  ⟨4543220,4770029⟩,
  ⟨4542686,4769518⟩,
  ⟨4542153,4769007⟩,
  ⟨4541621,4768498⟩,
  ⟨4541089,4767988⟩,
  ⟨4540557,4767480⟩,
  ⟨4540027,4766972⟩,
  ⟨4539497,4766464⟩,
  ⟨4538967,4765958⟩,
  ⟨4538438,4765451⟩,
  ⟨4537910,4764946⟩,
  ⟨4537382,4764441⟩
]

theorem screenA121100Block00768_00800 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00768 screenA121100Boundary00800 screenA121100Rows00768_00800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 768 screenA121100Rows00768_00800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows00800_00832 : List CellEndpoint := [
  ⟨4536855,4763936⟩,
  ⟨4536328,4763432⟩,
  ⟨4535803,4762929⟩,
  ⟨4535277,4762426⟩,
  ⟨4534753,4761924⟩,
  ⟨4534229,4761423⟩,
  ⟨4533705,4760922⟩,
  ⟨4533182,4760421⟩,
  ⟨4532660,4759921⟩,
  ⟨4532138,4759422⟩,
  ⟨4531617,4758923⟩,
  ⟨4531096,4758425⟩,
  ⟨4530576,4757927⟩,
  ⟨4530057,4757430⟩,
  ⟨4529538,4756934⟩,
  ⟨4529020,4756438⟩,
  ⟨4528502,4755943⟩,
  ⟨4527985,4755448⟩,
  ⟨4527469,4754954⟩,
  ⟨4526953,4754460⟩,
  ⟨4526437,4753967⟩,
  ⟨4525923,4753474⟩,
  ⟨4525409,4752982⟩,
  ⟨4524895,4752491⟩,
  ⟨4524382,4752000⟩,
  ⟨4523869,4751509⟩,
  ⟨4523357,4751020⟩,
  ⟨4522846,4750530⟩,
  ⟨4522335,4750042⟩,
  ⟨4521825,4749553⟩,
  ⟨4521315,4749066⟩,
  ⟨4520806,4748579⟩
]

theorem screenA121100Block00800_00832 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00800 screenA121100Boundary00832 screenA121100Rows00800_00832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 800 screenA121100Rows00800_00832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows00832_00864 : List CellEndpoint := [
  ⟨4520298,4748092⟩,
  ⟨4519790,4747606⟩,
  ⟨4519282,4747121⟩,
  ⟨4518775,4746636⟩,
  ⟨4518269,4746151⟩,
  ⟨4517763,4745667⟩,
  ⟨4517258,4745184⟩,
  ⟨4516753,4744701⟩,
  ⟨4516249,4744219⟩,
  ⟨4515746,4743737⟩,
  ⟨4515243,4743256⟩,
  ⟨4514740,4742775⟩,
  ⟨4514238,4742295⟩,
  ⟨4513737,4741815⟩,
  ⟨4513236,4741336⟩,
  ⟨4512736,4740858⟩,
  ⟨4512236,4740379⟩,
  ⟨4511737,4739902⟩,
  ⟨4511238,4739425⟩,
  ⟨4510740,4738948⟩,
  ⟨4510242,4738472⟩,
  ⟨4509745,4737997⟩,
  ⟨4509249,4737522⟩,
  ⟨4508753,4737047⟩,
  ⟨4508257,4736573⟩,
  ⟨4507762,4736100⟩,
  ⟨4507268,4735627⟩,
  ⟨4506774,4735154⟩,
  ⟨4506280,4734682⟩,
  ⟨4505787,4734211⟩,
  ⟨4505295,4733740⟩,
  ⟨4504803,4733270⟩
]

theorem screenA121100Block00832_00864 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00832 screenA121100Boundary00864 screenA121100Rows00832_00864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 832 screenA121100Rows00832_00864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows00864_00896 : List CellEndpoint := [
  ⟨4504312,4732800⟩,
  ⟨4503821,4732330⟩,
  ⟨4503331,4731861⟩,
  ⟨4502841,4731393⟩,
  ⟨4502352,4730925⟩,
  ⟨4501863,4730457⟩,
  ⟨4501375,4729991⟩,
  ⟨4500887,4729524⟩,
  ⟨4500400,4729058⟩,
  ⟨4499913,4728593⟩,
  ⟨4499427,4728128⟩,
  ⟨4498941,4727663⟩,
  ⟨4498456,4727199⟩,
  ⟨4497972,4726736⟩,
  ⟨4497487,4726273⟩,
  ⟨4497004,4725810⟩,
  ⟨4496521,4725348⟩,
  ⟨4496038,4724886⟩,
  ⟨4495556,4724425⟩,
  ⟨4495074,4723965⟩,
  ⟨4494593,4723505⟩,
  ⟨4494112,4723045⟩,
  ⟨4493632,4722586⟩,
  ⟨4493152,4722127⟩,
  ⟨4492673,4721669⟩,
  ⟨4492194,4721211⟩,
  ⟨4491716,4720754⟩,
  ⟨4491239,4720297⟩,
  ⟨4490761,4719841⟩,
  ⟨4490285,4719385⟩,
  ⟨4489808,4718929⟩,
  ⟨4489333,4718475⟩
]

theorem screenA121100Block00864_00896 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00864 screenA121100Boundary00896 screenA121100Rows00864_00896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 864 screenA121100Rows00864_00896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows00896_00928 : List CellEndpoint := [
  ⟨4488857,4718020⟩,
  ⟨4488383,4717566⟩,
  ⟨4487908,4717113⟩,
  ⟨4487434,4716659⟩,
  ⟨4486961,4716207⟩,
  ⟨4486488,4715755⟩,
  ⟨4486016,4715303⟩,
  ⟨4485544,4714852⟩,
  ⟨4485072,4714401⟩,
  ⟨4484601,4713951⟩,
  ⟨4484131,4713501⟩,
  ⟨4483661,4713052⟩,
  ⟨4483191,4712603⟩,
  ⟨4482722,4712154⟩,
  ⟨4482254,4711706⟩,
  ⟨4481786,4711259⟩,
  ⟨4481318,4710812⟩,
  ⟨4480851,4710365⟩,
  ⟨4480384,4709919⟩,
  ⟨4479918,4709473⟩,
  ⟨4479452,4709028⟩,
  ⟨4478986,4708583⟩,
  ⟨4478522,4708138⟩,
  ⟨4478057,4707694⟩,
  ⟨4477593,4707251⟩,
  ⟨4477130,4706808⟩,
  ⟨4476667,4706365⟩,
  ⟨4476204,4705923⟩,
  ⟨4475742,4705481⟩,
  ⟨4475280,4705040⟩,
  ⟨4474819,4704599⟩,
  ⟨4474358,4704158⟩
]

theorem screenA121100Block00896_00928 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00896 screenA121100Boundary00928 screenA121100Rows00896_00928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 896 screenA121100Rows00896_00928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows00928_00960 : List CellEndpoint := [
  ⟨4473898,4703718⟩,
  ⟨4473438,4703279⟩,
  ⟨4472979,4702840⟩,
  ⟨4472520,4702401⟩,
  ⟨4472061,4701963⟩,
  ⟨4471603,4701525⟩,
  ⟨4471146,4701087⟩,
  ⟨4470688,4700650⟩,
  ⟨4470232,4700214⟩,
  ⟨4469775,4699778⟩,
  ⟨4469320,4699342⟩,
  ⟨4468864,4698907⟩,
  ⟨4468409,4698472⟩,
  ⟨4467955,4698038⟩,
  ⟨4467501,4697604⟩,
  ⟨4467047,4697170⟩,
  ⟨4466594,4696737⟩,
  ⟨4466141,4696304⟩,
  ⟨4465689,4695872⟩,
  ⟨4465237,4695440⟩,
  ⟨4464785,4695008⟩,
  ⟨4464334,4694577⟩,
  ⟨4463884,4694147⟩,
  ⟨4463434,4693717⟩,
  ⟨4462984,4693287⟩,
  ⟨4462535,4692857⟩,
  ⟨4462086,4692428⟩,
  ⟨4461637,4692000⟩,
  ⟨4461189,4691572⟩,
  ⟨4460742,4691144⟩,
  ⟨4460295,4690717⟩,
  ⟨4459848,4690290⟩
]

theorem screenA121100Block00928_00960 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00928 screenA121100Boundary00960 screenA121100Rows00928_00960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 928 screenA121100Rows00928_00960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows00960_00992 : List CellEndpoint := [
  ⟨4459402,4689863⟩,
  ⟨4458956,4689437⟩,
  ⟨4458510,4689011⟩,
  ⟨4458065,4688586⟩,
  ⟨4457621,4688161⟩,
  ⟨4457176,4687737⟩,
  ⟨4456733,4687313⟩,
  ⟨4456289,4686889⟩,
  ⟨4455846,4686466⟩,
  ⟨4455404,4686043⟩,
  ⟨4454962,4685621⟩,
  ⟨4454520,4685199⟩,
  ⟨4454079,4684777⟩,
  ⟨4453638,4684356⟩,
  ⟨4453197,4683935⟩,
  ⟨4452757,4683514⟩,
  ⟨4452318,4683094⟩,
  ⟨4451878,4682675⟩,
  ⟨4451440,4682255⟩,
  ⟨4451001,4681836⟩,
  ⟨4450563,4681418⟩,
  ⟨4450126,4681000⟩,
  ⟨4449688,4680582⟩,
  ⟨4449252,4680165⟩,
  ⟨4448815,4679748⟩,
  ⟨4448379,4679331⟩,
  ⟨4447944,4678915⟩,
  ⟨4447509,4678499⟩,
  ⟨4447074,4678084⟩,
  ⟨4446639,4677669⟩,
  ⟨4446205,4677254⟩,
  ⟨4445772,4676840⟩
]

theorem screenA121100Block00960_00992 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00960 screenA121100Boundary00992 screenA121100Rows00960_00992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 960 screenA121100Rows00960_00992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows00992_01024 : List CellEndpoint := [
  ⟨4445339,4676426⟩,
  ⟨4444906,4676013⟩,
  ⟨4444474,4675600⟩,
  ⟨4444042,4675187⟩,
  ⟨4443610,4674775⟩,
  ⟨4443179,4674363⟩,
  ⟨4442748,4673951⟩,
  ⟨4442318,4673540⟩,
  ⟨4441888,4673129⟩,
  ⟨4441458,4672719⟩,
  ⟨4441029,4672309⟩,
  ⟨4440600,4671899⟩,
  ⟨4440171,4671490⟩,
  ⟨4439743,4671081⟩,
  ⟨4439316,4670673⟩,
  ⟨4438888,4670264⟩,
  ⟨4438461,4669857⟩,
  ⟨4438035,4669449⟩,
  ⟨4437609,4669042⟩,
  ⟨4437183,4668636⟩,
  ⟨4436758,4668229⟩,
  ⟨4436333,4667823⟩,
  ⟨4435908,4667418⟩,
  ⟨4435484,4667013⟩,
  ⟨4435060,4666608⟩,
  ⟨4434637,4666203⟩,
  ⟨4434214,4665799⟩,
  ⟨4433791,4665395⟩,
  ⟨4433368,4664992⟩,
  ⟨4432947,4664589⟩,
  ⟨4432525,4664186⟩,
  ⟨4432104,4663784⟩
]

theorem screenA121100Block00992_01024 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00992 screenA121100Boundary01024 screenA121100Rows00992_01024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 992 screenA121100Rows00992_01024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows00512_00576 : List CellEndpoint := screenA121100Rows00512_00544++screenA121100Rows00544_00576
theorem screenA121100Block00512_00576 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00512 screenA121100Boundary00576 screenA121100Rows00512_00576 :=
  screenA121100Block00512_00544.append screenA121100Block00544_00576

def screenA121100Rows00576_00640 : List CellEndpoint := screenA121100Rows00576_00608++screenA121100Rows00608_00640
theorem screenA121100Block00576_00640 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00576 screenA121100Boundary00640 screenA121100Rows00576_00640 :=
  screenA121100Block00576_00608.append screenA121100Block00608_00640

def screenA121100Rows00512_00640 : List CellEndpoint := screenA121100Rows00512_00576++screenA121100Rows00576_00640
theorem screenA121100Block00512_00640 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00512 screenA121100Boundary00640 screenA121100Rows00512_00640 :=
  screenA121100Block00512_00576.append screenA121100Block00576_00640

def screenA121100Rows00640_00704 : List CellEndpoint := screenA121100Rows00640_00672++screenA121100Rows00672_00704
theorem screenA121100Block00640_00704 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00640 screenA121100Boundary00704 screenA121100Rows00640_00704 :=
  screenA121100Block00640_00672.append screenA121100Block00672_00704

def screenA121100Rows00704_00768 : List CellEndpoint := screenA121100Rows00704_00736++screenA121100Rows00736_00768
theorem screenA121100Block00704_00768 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00704 screenA121100Boundary00768 screenA121100Rows00704_00768 :=
  screenA121100Block00704_00736.append screenA121100Block00736_00768

def screenA121100Rows00640_00768 : List CellEndpoint := screenA121100Rows00640_00704++screenA121100Rows00704_00768
theorem screenA121100Block00640_00768 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00640 screenA121100Boundary00768 screenA121100Rows00640_00768 :=
  screenA121100Block00640_00704.append screenA121100Block00704_00768

def screenA121100Rows00512_00768 : List CellEndpoint := screenA121100Rows00512_00640++screenA121100Rows00640_00768
theorem screenA121100Block00512_00768 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00512 screenA121100Boundary00768 screenA121100Rows00512_00768 :=
  screenA121100Block00512_00640.append screenA121100Block00640_00768

def screenA121100Rows00768_00832 : List CellEndpoint := screenA121100Rows00768_00800++screenA121100Rows00800_00832
theorem screenA121100Block00768_00832 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00768 screenA121100Boundary00832 screenA121100Rows00768_00832 :=
  screenA121100Block00768_00800.append screenA121100Block00800_00832

def screenA121100Rows00832_00896 : List CellEndpoint := screenA121100Rows00832_00864++screenA121100Rows00864_00896
theorem screenA121100Block00832_00896 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00832 screenA121100Boundary00896 screenA121100Rows00832_00896 :=
  screenA121100Block00832_00864.append screenA121100Block00864_00896

def screenA121100Rows00768_00896 : List CellEndpoint := screenA121100Rows00768_00832++screenA121100Rows00832_00896
theorem screenA121100Block00768_00896 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00768 screenA121100Boundary00896 screenA121100Rows00768_00896 :=
  screenA121100Block00768_00832.append screenA121100Block00832_00896

def screenA121100Rows00896_00960 : List CellEndpoint := screenA121100Rows00896_00928++screenA121100Rows00928_00960
theorem screenA121100Block00896_00960 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00896 screenA121100Boundary00960 screenA121100Rows00896_00960 :=
  screenA121100Block00896_00928.append screenA121100Block00928_00960

def screenA121100Rows00960_01024 : List CellEndpoint := screenA121100Rows00960_00992++screenA121100Rows00992_01024
theorem screenA121100Block00960_01024 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00960 screenA121100Boundary01024 screenA121100Rows00960_01024 :=
  screenA121100Block00960_00992.append screenA121100Block00992_01024

def screenA121100Rows00896_01024 : List CellEndpoint := screenA121100Rows00896_00960++screenA121100Rows00960_01024
theorem screenA121100Block00896_01024 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00896 screenA121100Boundary01024 screenA121100Rows00896_01024 :=
  screenA121100Block00896_00960.append screenA121100Block00960_01024

def screenA121100Rows00768_01024 : List CellEndpoint := screenA121100Rows00768_00896++screenA121100Rows00896_01024
theorem screenA121100Block00768_01024 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00768 screenA121100Boundary01024 screenA121100Rows00768_01024 :=
  screenA121100Block00768_00896.append screenA121100Block00896_01024

def screenA121100Rows00512_01024 : List CellEndpoint := screenA121100Rows00512_00768++screenA121100Rows00768_01024
theorem screenA121100Block00512_01024 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00512 screenA121100Boundary01024 screenA121100Rows00512_01024 :=
  screenA121100Block00512_00768.append screenA121100Block00768_01024

end V8.RealModel.ScreenGrid
