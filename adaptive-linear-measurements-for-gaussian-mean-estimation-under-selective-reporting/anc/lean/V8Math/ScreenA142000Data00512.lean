import V8Math.ScreenA142000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA142000Rows00512_00544 : List CellEndpoint := [
  ⟨4754249,4972382⟩,
  ⟨4753461,4971625⟩,
  ⟨4752676,4970870⟩,
  ⟨4751892,4970117⟩,
  ⟨4751109,4969364⟩,
  ⟨4750327,4968613⟩,
  ⟨4749547,4967864⟩,
  ⟨4748769,4967115⟩,
  ⟨4747991,4966369⟩,
  ⟨4747215,4965623⟩,
  ⟨4746441,4964879⟩,
  ⟨4745668,4964136⟩,
  ⟨4744896,4963394⟩,
  ⟨4744125,4962654⟩,
  ⟨4743356,4961915⟩,
  ⟨4742589,4961177⟩,
  ⟨4741822,4960441⟩,
  ⟨4741057,4959706⟩,
  ⟨4740293,4958972⟩,
  ⟨4739531,4958239⟩,
  ⟨4738770,4957508⟩,
  ⟨4738010,4956778⟩,
  ⟨4737251,4956049⟩,
  ⟨4736494,4955322⟩,
  ⟨4735738,4954596⟩,
  ⟨4734984,4953871⟩,
  ⟨4734230,4953147⟩,
  ⟨4733478,4952424⟩,
  ⟨4732728,4951703⟩,
  ⟨4731978,4950983⟩,
  ⟨4731230,4950265⟩,
  ⟨4730483,4949547⟩
]

theorem screenA142000Block00512_00544 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00512 screenA142000Boundary00544 screenA142000Rows00512_00544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 512 screenA142000Rows00512_00544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows00544_00576 : List CellEndpoint := [
  ⟨4729737,4948831⟩,
  ⟨4728993,4948116⟩,
  ⟨4728250,4947402⟩,
  ⟨4727508,4946689⟩,
  ⟨4726767,4945978⟩,
  ⟨4726028,4945267⟩,
  ⟨4725289,4944558⟩,
  ⟨4724552,4943851⟩,
  ⟨4723817,4943144⟩,
  ⟨4723082,4942438⟩,
  ⟨4722349,4941734⟩,
  ⟨4721617,4941031⟩,
  ⟨4720886,4940329⟩,
  ⟨4720156,4939628⟩,
  ⟨4719428,4938929⟩,
  ⟨4718701,4938230⟩,
  ⟨4717975,4937533⟩,
  ⟨4717250,4936837⟩,
  ⟨4716526,4936142⟩,
  ⟨4715803,4935448⟩,
  ⟨4715082,4934755⟩,
  ⟨4714362,4934064⟩,
  ⟨4713643,4933373⟩,
  ⟨4712925,4932684⟩,
  ⟨4712209,4931996⟩,
  ⟨4711493,4931309⟩,
  ⟨4710779,4930623⟩,
  ⟨4710065,4929938⟩,
  ⟨4709353,4929254⟩,
  ⟨4708643,4928572⟩,
  ⟨4707933,4927890⟩,
  ⟨4707224,4927210⟩
]

theorem screenA142000Block00544_00576 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00544 screenA142000Boundary00576 screenA142000Rows00544_00576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 544 screenA142000Rows00544_00576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows00576_00608 : List CellEndpoint := [
  ⟨4706517,4926530⟩,
  ⟨4705810,4925852⟩,
  ⟨4705105,4925175⟩,
  ⟨4704401,4924499⟩,
  ⟨4703698,4923824⟩,
  ⟨4702996,4923150⟩,
  ⟨4702295,4922477⟩,
  ⟨4701595,4921806⟩,
  ⟨4700897,4921135⟩,
  ⟨4700199,4920465⟩,
  ⟨4699503,4919797⟩,
  ⟨4698808,4919129⟩,
  ⟨4698113,4918463⟩,
  ⟨4697420,4917797⟩,
  ⟨4696728,4917133⟩,
  ⟨4696037,4916470⟩,
  ⟨4695347,4915807⟩,
  ⟨4694658,4915146⟩,
  ⟨4693971,4914486⟩,
  ⟨4693284,4913827⟩,
  ⟨4692598,4913169⟩,
  ⟨4691914,4912511⟩,
  ⟨4691230,4911855⟩,
  ⟨4690548,4911200⟩,
  ⟨4689866,4910546⟩,
  ⟨4689186,4909893⟩,
  ⟨4688506,4909241⟩,
  ⟨4687828,4908590⟩,
  ⟨4687151,4907940⟩,
  ⟨4686474,4907291⟩,
  ⟨4685799,4906643⟩,
  ⟨4685125,4905995⟩
]

theorem screenA142000Block00576_00608 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00576 screenA142000Boundary00608 screenA142000Rows00576_00608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 576 screenA142000Rows00576_00608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows00608_00640 : List CellEndpoint := [
  ⟨4684452,4905349⟩,
  ⟨4683780,4904704⟩,
  ⟨4683108,4904060⟩,
  ⟨4682438,4903417⟩,
  ⟨4681769,4902775⟩,
  ⟨4681101,4902133⟩,
  ⟨4680434,4901493⟩,
  ⟨4679767,4900854⟩,
  ⟨4679102,4900215⟩,
  ⟨4678438,4899578⟩,
  ⟨4677775,4898942⟩,
  ⟨4677113,4898306⟩,
  ⟨4676451,4897672⟩,
  ⟨4675791,4897038⟩,
  ⟨4675132,4896405⟩,
  ⟨4674473,4895774⟩,
  ⟨4673816,4895143⟩,
  ⟨4673160,4894513⟩,
  ⟨4672504,4893884⟩,
  ⟨4671850,4893256⟩,
  ⟨4671196,4892629⟩,
  ⟨4670544,4892003⟩,
  ⟨4669892,4891378⟩,
  ⟨4669242,4890754⟩,
  ⟨4668592,4890130⟩,
  ⟨4667943,4889508⟩,
  ⟨4667295,4888886⟩,
  ⟨4666648,4888266⟩,
  ⟨4666002,4887646⟩,
  ⟨4665357,4887027⟩,
  ⟨4664713,4886409⟩,
  ⟨4664070,4885792⟩
]

theorem screenA142000Block00608_00640 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00608 screenA142000Boundary00640 screenA142000Rows00608_00640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 608 screenA142000Rows00608_00640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows00640_00672 : List CellEndpoint := [
  ⟨4663428,4885176⟩,
  ⟨4662786,4884561⟩,
  ⟨4662146,4883946⟩,
  ⟨4661507,4883333⟩,
  ⟨4660868,4882720⟩,
  ⟨4660230,4882108⟩,
  ⟨4659594,4881498⟩,
  ⟨4658958,4880888⟩,
  ⟨4658323,4880279⟩,
  ⟨4657689,4879670⟩,
  ⟨4657055,4879063⟩,
  ⟨4656423,4878456⟩,
  ⟨4655792,4877851⟩,
  ⟨4655161,4877246⟩,
  ⟨4654532,4876642⟩,
  ⟨4653903,4876039⟩,
  ⟨4653275,4875437⟩,
  ⟨4652648,4874835⟩,
  ⟨4652022,4874235⟩,
  ⟨4651397,4873635⟩,
  ⟨4650772,4873036⟩,
  ⟨4650149,4872438⟩,
  ⟨4649526,4871841⟩,
  ⟨4648904,4871245⟩,
  ⟨4648283,4870649⟩,
  ⟨4647663,4870055⟩,
  ⟨4647044,4869461⟩,
  ⟨4646426,4868868⟩,
  ⟨4645808,4868276⟩,
  ⟨4645192,4867684⟩,
  ⟨4644576,4867094⟩,
  ⟨4643961,4866504⟩
]

theorem screenA142000Block00640_00672 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00640 screenA142000Boundary00672 screenA142000Rows00640_00672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 640 screenA142000Rows00640_00672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows00672_00704 : List CellEndpoint := [
  ⟨4643347,4865915⟩,
  ⟨4642733,4865327⟩,
  ⟨4642121,4864739⟩,
  ⟨4641509,4864153⟩,
  ⟨4640899,4863567⟩,
  ⟨4640289,4862982⟩,
  ⟨4639679,4862398⟩,
  ⟨4639071,4861815⟩,
  ⟨4638464,4861232⟩,
  ⟨4637857,4860651⟩,
  ⟨4637251,4860070⟩,
  ⟨4636646,4859489⟩,
  ⟨4636042,4858910⟩,
  ⟨4635438,4858331⟩,
  ⟨4634836,4857754⟩,
  ⟨4634234,4857177⟩,
  ⟨4633633,4856600⟩,
  ⟨4633033,4856025⟩,
  ⟨4632433,4855450⟩,
  ⟨4631834,4854876⟩,
  ⟨4631237,4854303⟩,
  ⟨4630640,4853731⟩,
  ⟨4630043,4853159⟩,
  ⟨4629448,4852588⟩,
  ⟨4628853,4852018⟩,
  ⟨4628259,4851448⟩,
  ⟨4627666,4850880⟩,
  ⟨4627074,4850312⟩,
  ⟨4626482,4849745⟩,
  ⟨4625891,4849178⟩,
  ⟨4625301,4848613⟩,
  ⟨4624712,4848048⟩
]

theorem screenA142000Block00672_00704 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00672 screenA142000Boundary00704 screenA142000Rows00672_00704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 672 screenA142000Rows00672_00704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows00704_00736 : List CellEndpoint := [
  ⟨4624124,4847484⟩,
  ⟨4623536,4846920⟩,
  ⟨4622949,4846358⟩,
  ⟨4622363,4845796⟩,
  ⟨4621777,4845235⟩,
  ⟨4621193,4844674⟩,
  ⟨4620609,4844114⟩,
  ⟨4620026,4843555⟩,
  ⟨4619443,4842997⟩,
  ⟨4618861,4842440⟩,
  ⟨4618280,4841883⟩,
  ⟨4617700,4841327⟩,
  ⟨4617121,4840771⟩,
  ⟨4616542,4840217⟩,
  ⟨4615964,4839663⟩,
  ⟨4615387,4839109⟩,
  ⟨4614810,4838557⟩,
  ⟨4614235,4838005⟩,
  ⟨4613660,4837454⟩,
  ⟨4613085,4836903⟩,
  ⟨4612512,4836354⟩,
  ⟨4611939,4835805⟩,
  ⟨4611367,4835256⟩,
  ⟨4610795,4834709⟩,
  ⟨4610225,4834162⟩,
  ⟨4609655,4833616⟩,
  ⟨4609085,4833070⟩,
  ⟨4608517,4832525⟩,
  ⟨4607949,4831981⟩,
  ⟨4607382,4831438⟩,
  ⟨4606816,4830895⟩,
  ⟨4606250,4830353⟩
]

theorem screenA142000Block00704_00736 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00704 screenA142000Boundary00736 screenA142000Rows00704_00736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 704 screenA142000Rows00704_00736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows00736_00768 : List CellEndpoint := [
  ⟨4605685,4829811⟩,
  ⟨4605121,4829270⟩,
  ⟨4604557,4828730⟩,
  ⟨4603994,4828191⟩,
  ⟨4603432,4827652⟩,
  ⟨4602870,4827114⟩,
  ⟨4602310,4826577⟩,
  ⟨4601749,4826040⟩,
  ⟨4601190,4825504⟩,
  ⟨4600631,4824969⟩,
  ⟨4600073,4824434⟩,
  ⟨4599516,4823900⟩,
  ⟨4598959,4823366⟩,
  ⟨4598403,4822834⟩,
  ⟨4597848,4822302⟩,
  ⟨4597293,4821770⟩,
  ⟨4596739,4821239⟩,
  ⟨4596186,4820709⟩,
  ⟨4595633,4820180⟩,
  ⟨4595081,4819651⟩,
  ⟨4594530,4819123⟩,
  ⟨4593979,4818595⟩,
  ⟨4593429,4818068⟩,
  ⟨4592880,4817542⟩,
  ⟨4592331,4817016⟩,
  ⟨4591783,4816491⟩,
  ⟨4591236,4815967⟩,
  ⟨4590689,4815443⟩,
  ⟨4590143,4814920⟩,
  ⟨4589598,4814398⟩,
  ⟨4589053,4813876⟩,
  ⟨4588509,4813355⟩
]

theorem screenA142000Block00736_00768 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00736 screenA142000Boundary00768 screenA142000Rows00736_00768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 736 screenA142000Rows00736_00768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows00768_00800 : List CellEndpoint := [
  ⟨4587966,4812834⟩,
  ⟨4587423,4812314⟩,
  ⟨4586881,4811795⟩,
  ⟨4586339,4811276⟩,
  ⟨4585799,4810758⟩,
  ⟨4585258,4810241⟩,
  ⟨4584719,4809724⟩,
  ⟨4584180,4809208⟩,
  ⟨4583642,4808692⟩,
  ⟨4583104,4808177⟩,
  ⟨4582567,4807663⟩,
  ⟨4582031,4807149⟩,
  ⟨4581495,4806636⟩,
  ⟨4580960,4806123⟩,
  ⟨4580425,4805611⟩,
  ⟨4579891,4805100⟩,
  ⟨4579358,4804589⟩,
  ⟨4578826,4804079⟩,
  ⟨4578294,4803570⟩,
  ⟨4577762,4803061⟩,
  ⟨4577231,4802552⟩,
  ⟨4576701,4802045⟩,
  ⟨4576172,4801538⟩,
  ⟨4575643,4801031⟩,
  ⟨4575115,4800525⟩,
  ⟨4574587,4800020⟩,
  ⟨4574060,4799515⟩,
  ⟨4573533,4799011⟩,
  ⟨4573007,4798507⟩,
  ⟨4572482,4798004⟩,
  ⟨4571957,4797501⟩,
  ⟨4571433,4797000⟩
]

theorem screenA142000Block00768_00800 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00768 screenA142000Boundary00800 screenA142000Rows00768_00800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 768 screenA142000Rows00768_00800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows00800_00832 : List CellEndpoint := [
  ⟨4570910,4796498⟩,
  ⟨4570387,4795998⟩,
  ⟨4569865,4795497⟩,
  ⟨4569343,4794998⟩,
  ⟨4568822,4794499⟩,
  ⟨4568301,4794000⟩,
  ⟨4567781,4793503⟩,
  ⟨4567262,4793005⟩,
  ⟨4566743,4792509⟩,
  ⟨4566225,4792012⟩,
  ⟨4565708,4791517⟩,
  ⟨4565191,4791022⟩,
  ⟨4564674,4790527⟩,
  ⟨4564159,4790033⟩,
  ⟨4563643,4789540⟩,
  ⟨4563129,4789047⟩,
  ⟨4562615,4788555⟩,
  ⟨4562101,4788063⟩,
  ⟨4561588,4787572⟩,
  ⟨4561076,4787082⟩,
  ⟨4560564,4786592⟩,
  ⟨4560053,4786102⟩,
  ⟨4559542,4785613⟩,
  ⟨4559032,4785125⟩,
  ⟨4558522,4784637⟩,
  ⟨4558014,4784150⟩,
  ⟨4557505,4783663⟩,
  ⟨4556997,4783177⟩,
  ⟨4556490,4782691⟩,
  ⟨4555983,4782206⟩,
  ⟨4555477,4781722⟩,
  ⟨4554972,4781238⟩
]

theorem screenA142000Block00800_00832 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00800 screenA142000Boundary00832 screenA142000Rows00800_00832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 800 screenA142000Rows00800_00832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows00832_00864 : List CellEndpoint := [
  ⟨4554467,4780754⟩,
  ⟨4553962,4780271⟩,
  ⟨4553458,4779789⟩,
  ⟨4552955,4779307⟩,
  ⟨4552452,4778826⟩,
  ⟨4551950,4778345⟩,
  ⟨4551448,4777865⟩,
  ⟨4550947,4777385⟩,
  ⟨4550446,4776906⟩,
  ⟨4549946,4776427⟩,
  ⟨4549447,4775949⟩,
  ⟨4548948,4775471⟩,
  ⟨4548449,4774994⟩,
  ⟨4547951,4774517⟩,
  ⟨4547454,4774041⟩,
  ⟨4546957,4773566⟩,
  ⟨4546461,4773090⟩,
  ⟨4545965,4772616⟩,
  ⟨4545470,4772142⟩,
  ⟨4544975,4771668⟩,
  ⟨4544481,4771195⟩,
  ⟨4543987,4770723⟩,
  ⟨4543494,4770251⟩,
  ⟨4543001,4769779⟩,
  ⟨4542509,4769308⟩,
  ⟨4542018,4768838⟩,
  ⟨4541527,4768368⟩,
  ⟨4541036,4767899⟩,
  ⟨4540546,4767430⟩,
  ⟨4540057,4766961⟩,
  ⟨4539568,4766493⟩,
  ⟨4539079,4766026⟩
]

theorem screenA142000Block00832_00864 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00832 screenA142000Boundary00864 screenA142000Rows00832_00864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 832 screenA142000Rows00832_00864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows00864_00896 : List CellEndpoint := [
  ⟨4538592,4765559⟩,
  ⟨4538104,4765092⟩,
  ⟨4537617,4764627⟩,
  ⟨4537131,4764161⟩,
  ⟨4536645,4763696⟩,
  ⟨4536160,4763232⟩,
  ⟨4535675,4762768⟩,
  ⟨4535191,4762304⟩,
  ⟨4534707,4761841⟩,
  ⟨4534223,4761379⟩,
  ⟨4533741,4760917⟩,
  ⟨4533258,4760455⟩,
  ⟨4532777,4759994⟩,
  ⟨4532295,4759534⟩,
  ⟨4531814,4759073⟩,
  ⟨4531334,4758614⟩,
  ⟨4530854,4758155⟩,
  ⟨4530375,4757696⟩,
  ⟨4529896,4757238⟩,
  ⟨4529418,4756780⟩,
  ⟨4528940,4756323⟩,
  ⟨4528463,4755866⟩,
  ⟨4527986,4755410⟩,
  ⟨4527510,4754954⟩,
  ⟨4527034,4754499⟩,
  ⟨4526559,4754044⟩,
  ⟨4526084,4753590⟩,
  ⟨4525609,4753136⟩,
  ⟨4525135,4752683⟩,
  ⟨4524662,4752230⟩,
  ⟨4524189,4751777⟩,
  ⟨4523717,4751325⟩
]

theorem screenA142000Block00864_00896 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00864 screenA142000Boundary00896 screenA142000Rows00864_00896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 864 screenA142000Rows00864_00896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows00896_00928 : List CellEndpoint := [
  ⟨4523245,4750874⟩,
  ⟨4522773,4750423⟩,
  ⟨4522302,4749972⟩,
  ⟨4521832,4749522⟩,
  ⟨4521362,4749072⟩,
  ⟨4520892,4748623⟩,
  ⟨4520423,4748174⟩,
  ⟨4519954,4747726⟩,
  ⟨4519486,4747278⟩,
  ⟨4519019,4746831⟩,
  ⟨4518551,4746384⟩,
  ⟨4518085,4745937⟩,
  ⟨4517618,4745491⟩,
  ⟨4517153,4745045⟩,
  ⟨4516687,4744600⟩,
  ⟨4516222,4744156⟩,
  ⟨4515758,4743711⟩,
  ⟨4515294,4743268⟩,
  ⟨4514831,4742824⟩,
  ⟨4514368,4742381⟩,
  ⟨4513905,4741939⟩,
  ⟨4513443,4741497⟩,
  ⟨4512981,4741055⟩,
  ⟨4512520,4740614⟩,
  ⟨4512060,4740173⟩,
  ⟨4511599,4739733⟩,
  ⟨4511139,4739293⟩,
  ⟨4510680,4738854⟩,
  ⟨4510221,4738415⟩,
  ⟨4509763,4737977⟩,
  ⟨4509305,4737539⟩,
  ⟨4508847,4737101⟩
]

theorem screenA142000Block00896_00928 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00896 screenA142000Boundary00928 screenA142000Rows00896_00928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 896 screenA142000Rows00896_00928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows00928_00960 : List CellEndpoint := [
  ⟨4508390,4736664⟩,
  ⟨4507934,4736227⟩,
  ⟨4507477,4735791⟩,
  ⟨4507022,4735355⟩,
  ⟨4506566,4734919⟩,
  ⟨4506112,4734484⟩,
  ⟨4505657,4734050⟩,
  ⟨4505203,4733616⟩,
  ⟨4504750,4733182⟩,
  ⟨4504297,4732749⟩,
  ⟨4503844,4732316⟩,
  ⟨4503392,4731883⟩,
  ⟨4502940,4731451⟩,
  ⟨4502489,4731020⟩,
  ⟨4502038,4730588⟩,
  ⟨4501588,4730158⟩,
  ⟨4501138,4729727⟩,
  ⟨4500688,4729297⟩,
  ⟨4500239,4728868⟩,
  ⟨4499790,4728439⟩,
  ⟨4499342,4728010⟩,
  ⟨4498894,4727582⟩,
  ⟨4498447,4727154⟩,
  ⟨4498000,4726727⟩,
  ⟨4497553,4726300⟩,
  ⟨4497107,4725873⟩,
  ⟨4496661,4725447⟩,
  ⟨4496216,4725021⟩,
  ⟨4495771,4724596⟩,
  ⟨4495327,4724171⟩,
  ⟨4494883,4723746⟩,
  ⟨4494439,4723322⟩
]

theorem screenA142000Block00928_00960 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00928 screenA142000Boundary00960 screenA142000Rows00928_00960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 928 screenA142000Rows00928_00960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows00960_00992 : List CellEndpoint := [
  ⟨4493996,4722898⟩,
  ⟨4493553,4722475⟩,
  ⟨4493111,4722052⟩,
  ⟨4492669,4721629⟩,
  ⟨4492228,4721207⟩,
  ⟨4491787,4720786⟩,
  ⟨4491346,4720364⟩,
  ⟨4490906,4719943⟩,
  ⟨4490466,4719523⟩,
  ⟨4490027,4719103⟩,
  ⟨4489588,4718683⟩,
  ⟨4489149,4718264⟩,
  ⟨4488711,4717845⟩,
  ⟨4488273,4717426⟩,
  ⟨4487836,4717008⟩,
  ⟨4487399,4716590⟩,
  ⟨4486962,4716173⟩,
  ⟨4486526,4715756⟩,
  ⟨4486091,4715340⟩,
  ⟨4485655,4714923⟩,
  ⟨4485220,4714508⟩,
  ⟨4484786,4714092⟩,
  ⟨4484352,4713677⟩,
  ⟨4483918,4713263⟩,
  ⟨4483485,4712848⟩,
  ⟨4483052,4712435⟩,
  ⟨4482620,4712021⟩,
  ⟨4482187,4711608⟩,
  ⟨4481756,4711195⟩,
  ⟨4481324,4710783⟩,
  ⟨4480894,4710371⟩,
  ⟨4480463,4709960⟩
]

theorem screenA142000Block00960_00992 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00960 screenA142000Boundary00992 screenA142000Rows00960_00992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 960 screenA142000Rows00960_00992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows00992_01024 : List CellEndpoint := [
  ⟨4480033,4709549⟩,
  ⟨4479603,4709138⟩,
  ⟨4479174,4708727⟩,
  ⟨4478745,4708317⟩,
  ⟨4478317,4707908⟩,
  ⟨4477889,4707499⟩,
  ⟨4477461,4707090⟩,
  ⟨4477033,4706681⟩,
  ⟨4476606,4706273⟩,
  ⟨4476180,4705865⟩,
  ⟨4475754,4705458⟩,
  ⟨4475328,4705051⟩,
  ⟨4474903,4704644⟩,
  ⟨4474478,4704238⟩,
  ⟨4474053,4703832⟩,
  ⟨4473629,4703427⟩,
  ⟨4473205,4703022⟩,
  ⟨4472781,4702617⟩,
  ⟨4472358,4702212⟩,
  ⟨4471936,4701808⟩,
  ⟨4471513,4701405⟩,
  ⟨4471091,4701001⟩,
  ⟨4470670,4700599⟩,
  ⟨4470248,4700196⟩,
  ⟨4469828,4699794⟩,
  ⟨4469407,4699392⟩,
  ⟨4468987,4698991⟩,
  ⟨4468567,4698589⟩,
  ⟨4468148,4698189⟩,
  ⟨4467729,4697788⟩,
  ⟨4467311,4697388⟩,
  ⟨4466892,4696989⟩
]

theorem screenA142000Block00992_01024 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00992 screenA142000Boundary01024 screenA142000Rows00992_01024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 992 screenA142000Rows00992_01024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows00512_00576 : List CellEndpoint := screenA142000Rows00512_00544++screenA142000Rows00544_00576
theorem screenA142000Block00512_00576 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00512 screenA142000Boundary00576 screenA142000Rows00512_00576 :=
  screenA142000Block00512_00544.append screenA142000Block00544_00576

def screenA142000Rows00576_00640 : List CellEndpoint := screenA142000Rows00576_00608++screenA142000Rows00608_00640
theorem screenA142000Block00576_00640 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00576 screenA142000Boundary00640 screenA142000Rows00576_00640 :=
  screenA142000Block00576_00608.append screenA142000Block00608_00640

def screenA142000Rows00512_00640 : List CellEndpoint := screenA142000Rows00512_00576++screenA142000Rows00576_00640
theorem screenA142000Block00512_00640 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00512 screenA142000Boundary00640 screenA142000Rows00512_00640 :=
  screenA142000Block00512_00576.append screenA142000Block00576_00640

def screenA142000Rows00640_00704 : List CellEndpoint := screenA142000Rows00640_00672++screenA142000Rows00672_00704
theorem screenA142000Block00640_00704 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00640 screenA142000Boundary00704 screenA142000Rows00640_00704 :=
  screenA142000Block00640_00672.append screenA142000Block00672_00704

def screenA142000Rows00704_00768 : List CellEndpoint := screenA142000Rows00704_00736++screenA142000Rows00736_00768
theorem screenA142000Block00704_00768 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00704 screenA142000Boundary00768 screenA142000Rows00704_00768 :=
  screenA142000Block00704_00736.append screenA142000Block00736_00768

def screenA142000Rows00640_00768 : List CellEndpoint := screenA142000Rows00640_00704++screenA142000Rows00704_00768
theorem screenA142000Block00640_00768 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00640 screenA142000Boundary00768 screenA142000Rows00640_00768 :=
  screenA142000Block00640_00704.append screenA142000Block00704_00768

def screenA142000Rows00512_00768 : List CellEndpoint := screenA142000Rows00512_00640++screenA142000Rows00640_00768
theorem screenA142000Block00512_00768 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00512 screenA142000Boundary00768 screenA142000Rows00512_00768 :=
  screenA142000Block00512_00640.append screenA142000Block00640_00768

def screenA142000Rows00768_00832 : List CellEndpoint := screenA142000Rows00768_00800++screenA142000Rows00800_00832
theorem screenA142000Block00768_00832 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00768 screenA142000Boundary00832 screenA142000Rows00768_00832 :=
  screenA142000Block00768_00800.append screenA142000Block00800_00832

def screenA142000Rows00832_00896 : List CellEndpoint := screenA142000Rows00832_00864++screenA142000Rows00864_00896
theorem screenA142000Block00832_00896 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00832 screenA142000Boundary00896 screenA142000Rows00832_00896 :=
  screenA142000Block00832_00864.append screenA142000Block00864_00896

def screenA142000Rows00768_00896 : List CellEndpoint := screenA142000Rows00768_00832++screenA142000Rows00832_00896
theorem screenA142000Block00768_00896 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00768 screenA142000Boundary00896 screenA142000Rows00768_00896 :=
  screenA142000Block00768_00832.append screenA142000Block00832_00896

def screenA142000Rows00896_00960 : List CellEndpoint := screenA142000Rows00896_00928++screenA142000Rows00928_00960
theorem screenA142000Block00896_00960 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00896 screenA142000Boundary00960 screenA142000Rows00896_00960 :=
  screenA142000Block00896_00928.append screenA142000Block00928_00960

def screenA142000Rows00960_01024 : List CellEndpoint := screenA142000Rows00960_00992++screenA142000Rows00992_01024
theorem screenA142000Block00960_01024 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00960 screenA142000Boundary01024 screenA142000Rows00960_01024 :=
  screenA142000Block00960_00992.append screenA142000Block00992_01024

def screenA142000Rows00896_01024 : List CellEndpoint := screenA142000Rows00896_00960++screenA142000Rows00960_01024
theorem screenA142000Block00896_01024 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00896 screenA142000Boundary01024 screenA142000Rows00896_01024 :=
  screenA142000Block00896_00960.append screenA142000Block00960_01024

def screenA142000Rows00768_01024 : List CellEndpoint := screenA142000Rows00768_00896++screenA142000Rows00896_01024
theorem screenA142000Block00768_01024 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00768 screenA142000Boundary01024 screenA142000Rows00768_01024 :=
  screenA142000Block00768_00896.append screenA142000Block00896_01024

def screenA142000Rows00512_01024 : List CellEndpoint := screenA142000Rows00512_00768++screenA142000Rows00768_01024
theorem screenA142000Block00512_01024 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00512 screenA142000Boundary01024 screenA142000Rows00512_01024 :=
  screenA142000Block00512_00768.append screenA142000Block00768_01024

end V8.RealModel.ScreenGrid
