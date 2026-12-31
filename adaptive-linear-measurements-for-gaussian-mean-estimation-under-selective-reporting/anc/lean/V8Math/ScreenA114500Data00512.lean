import V8Math.ScreenA114500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA114500Rows00512_00544 : List CellEndpoint := [
  ⟨4707527,4927584⟩,
  ⟨4706733,4926821⟩,
  ⟨4705940,4926060⟩,
  ⟨4705149,4925299⟩,
  ⟨4704359,4924541⟩,
  ⟨4703570,4923784⟩,
  ⟨4702783,4923028⟩,
  ⟨4701997,4922273⟩,
  ⟨4701212,4921520⟩,
  ⟨4700429,4920768⟩,
  ⟨4699648,4920017⟩,
  ⟨4698867,4919268⟩,
  ⟨4698089,4918520⟩,
  ⟨4697311,4917773⟩,
  ⟨4696535,4917028⟩,
  ⟨4695760,4916284⟩,
  ⟨4694986,4915542⟩,
  ⟨4694214,4914800⟩,
  ⟨4693443,4914060⟩,
  ⟨4692674,4913321⟩,
  ⟨4691906,4912584⟩,
  ⟨4691139,4911848⟩,
  ⟨4690373,4911113⟩,
  ⟨4689609,4910379⟩,
  ⟨4688846,4909647⟩,
  ⟨4688085,4908916⟩,
  ⟨4687324,4908186⟩,
  ⟨4686565,4907457⟩,
  ⟨4685808,4906730⟩,
  ⟨4685051,4906004⟩,
  ⟨4684296,4905279⟩,
  ⟨4683542,4904555⟩
]

theorem screenA114500Block00512_00544 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00512 screenA114500Boundary00544 screenA114500Rows00512_00544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 512 screenA114500Rows00512_00544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows00544_00576 : List CellEndpoint := [
  ⟨4682790,4903833⟩,
  ⟨4682038,4903111⟩,
  ⟨4681288,4902391⟩,
  ⟨4680539,4901673⟩,
  ⟨4679792,4900955⟩,
  ⟨4679046,4900239⟩,
  ⟨4678301,4899524⟩,
  ⟨4677557,4898810⟩,
  ⟨4676814,4898097⟩,
  ⟨4676073,4897386⟩,
  ⟨4675333,4896675⟩,
  ⟨4674594,4895966⟩,
  ⟨4673856,4895258⟩,
  ⟨4673120,4894552⟩,
  ⟨4672385,4893846⟩,
  ⟨4671650,4893141⟩,
  ⟨4670918,4892438⟩,
  ⟨4670186,4891736⟩,
  ⟨4669456,4891035⟩,
  ⟨4668726,4890335⟩,
  ⟨4667998,4889637⟩,
  ⟨4667271,4888939⟩,
  ⟨4666546,4888243⟩,
  ⟨4665821,4887548⟩,
  ⟨4665098,4886854⟩,
  ⟨4664376,4886161⟩,
  ⟨4663655,4885469⟩,
  ⟨4662935,4884778⟩,
  ⟨4662216,4884088⟩,
  ⟨4661499,4883400⟩,
  ⟨4660782,4882713⟩,
  ⟨4660067,4882026⟩
]

theorem screenA114500Block00544_00576 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00544 screenA114500Boundary00576 screenA114500Rows00544_00576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 544 screenA114500Rows00544_00576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows00576_00608 : List CellEndpoint := [
  ⟨4659353,4881341⟩,
  ⟨4658640,4880657⟩,
  ⟨4657928,4879974⟩,
  ⟨4657217,4879292⟩,
  ⟨4656508,4878611⟩,
  ⟨4655799,4877932⟩,
  ⟨4655092,4877253⟩,
  ⟨4654386,4876576⟩,
  ⟨4653680,4875899⟩,
  ⟨4652976,4875224⟩,
  ⟨4652273,4874549⟩,
  ⟨4651572,4873876⟩,
  ⟨4650871,4873204⟩,
  ⟨4650171,4872533⟩,
  ⟨4649473,4871863⟩,
  ⟨4648775,4871194⟩,
  ⟨4648079,4870526⟩,
  ⟨4647383,4869859⟩,
  ⟨4646689,4869193⟩,
  ⟨4645996,4868528⟩,
  ⟨4645304,4867864⟩,
  ⟨4644613,4867201⟩,
  ⟨4643923,4866539⟩,
  ⟨4643234,4865878⟩,
  ⟨4642546,4865219⟩,
  ⟨4641859,4864560⟩,
  ⟨4641173,4863902⟩,
  ⟨4640489,4863246⟩,
  ⟨4639805,4862590⟩,
  ⟨4639122,4861935⟩,
  ⟨4638441,4861281⟩,
  ⟨4637760,4860629⟩
]

theorem screenA114500Block00576_00608 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00576 screenA114500Boundary00608 screenA114500Rows00576_00608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 576 screenA114500Rows00576_00608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows00608_00640 : List CellEndpoint := [
  ⟨4637081,4859977⟩,
  ⟨4636402,4859326⟩,
  ⟨4635724,4858676⟩,
  ⟨4635048,4858028⟩,
  ⟨4634372,4857380⟩,
  ⟨4633698,4856733⟩,
  ⟨4633024,4856087⟩,
  ⟨4632352,4855442⟩,
  ⟨4631681,4854799⟩,
  ⟨4631010,4854156⟩,
  ⟨4630341,4853514⟩,
  ⟨4629672,4852873⟩,
  ⟨4629005,4852233⟩,
  ⟨4628338,4851593⟩,
  ⟨4627673,4850955⟩,
  ⟨4627008,4850318⟩,
  ⟨4626344,4849682⟩,
  ⟨4625682,4849047⟩,
  ⟨4625020,4848412⟩,
  ⟨4624359,4847779⟩,
  ⟨4623700,4847146⟩,
  ⟨4623041,4846515⟩,
  ⟨4622383,4845884⟩,
  ⟨4621726,4845254⟩,
  ⟨4621071,4844625⟩,
  ⟨4620416,4843998⟩,
  ⟨4619762,4843371⟩,
  ⟨4619109,4842745⟩,
  ⟨4618457,4842119⟩,
  ⟨4617805,4841495⟩,
  ⟨4617155,4840872⟩,
  ⟨4616506,4840249⟩
]

theorem screenA114500Block00608_00640 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00608 screenA114500Boundary00640 screenA114500Rows00608_00640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 608 screenA114500Rows00608_00640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows00640_00672 : List CellEndpoint := [
  ⟨4615857,4839628⟩,
  ⟨4615210,4839007⟩,
  ⟨4614564,4838387⟩,
  ⟨4613918,4837769⟩,
  ⟨4613273,4837151⟩,
  ⟨4612630,4836534⟩,
  ⟨4611987,4835917⟩,
  ⟨4611345,4835302⟩,
  ⟨4610704,4834688⟩,
  ⟨4610064,4834074⟩,
  ⟨4609424,4833461⟩,
  ⟨4608786,4832850⟩,
  ⟨4608149,4832239⟩,
  ⟨4607512,4831629⟩,
  ⟨4606876,4831019⟩,
  ⟨4606242,4830411⟩,
  ⟨4605608,4829803⟩,
  ⟨4604975,4829197⟩,
  ⟨4604343,4828591⟩,
  ⟨4603712,4827986⟩,
  ⟨4603081,4827382⟩,
  ⟨4602452,4826779⟩,
  ⟨4601823,4826176⟩,
  ⟨4601195,4825575⟩,
  ⟨4600569,4824974⟩,
  ⟨4599943,4824374⟩,
  ⟨4599317,4823775⟩,
  ⟨4598693,4823177⟩,
  ⟨4598070,4822579⟩,
  ⟨4597447,4821983⟩,
  ⟨4596825,4821387⟩,
  ⟨4596205,4820792⟩
]

theorem screenA114500Block00640_00672 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00640 screenA114500Boundary00672 screenA114500Rows00640_00672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 640 screenA114500Rows00640_00672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows00672_00704 : List CellEndpoint := [
  ⟨4595585,4820198⟩,
  ⟨4594965,4819605⟩,
  ⟨4594347,4819012⟩,
  ⟨4593730,4818420⟩,
  ⟨4593113,4817829⟩,
  ⟨4592497,4817239⟩,
  ⟨4591882,4816650⟩,
  ⟨4591268,4816062⟩,
  ⟨4590655,4815474⟩,
  ⟨4590042,4814887⟩,
  ⟨4589430,4814301⟩,
  ⟨4588819,4813716⟩,
  ⟨4588209,4813131⟩,
  ⟨4587600,4812548⟩,
  ⟨4586992,4811965⟩,
  ⟨4586384,4811382⟩,
  ⟨4585777,4810801⟩,
  ⟨4585171,4810221⟩,
  ⟨4584566,4809641⟩,
  ⟨4583962,4809062⟩,
  ⟨4583358,4808483⟩,
  ⟨4582755,4807906⟩,
  ⟨4582153,4807329⟩,
  ⟨4581552,4806753⟩,
  ⟨4580952,4806178⟩,
  ⟨4580352,4805604⟩,
  ⟨4579753,4805030⟩,
  ⟨4579155,4804457⟩,
  ⟨4578558,4803885⟩,
  ⟨4577961,4803314⟩,
  ⟨4577366,4802743⟩,
  ⟨4576771,4802173⟩
]

theorem screenA114500Block00672_00704 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00672 screenA114500Boundary00704 screenA114500Rows00672_00704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 672 screenA114500Rows00672_00704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows00704_00736 : List CellEndpoint := [
  ⟨4576177,4801604⟩,
  ⟨4575583,4801036⟩,
  ⟨4574990,4800468⟩,
  ⟨4574399,4799901⟩,
  ⟨4573808,4799335⟩,
  ⟨4573217,4798769⟩,
  ⟨4572628,4798205⟩,
  ⟨4572039,4797641⟩,
  ⟨4571451,4797077⟩,
  ⟨4570863,4796515⟩,
  ⟨4570277,4795953⟩,
  ⟨4569691,4795392⟩,
  ⟨4569106,4794832⟩,
  ⟨4568522,4794272⟩,
  ⟨4567938,4793713⟩,
  ⟨4567355,4793155⟩,
  ⟨4566773,4792598⟩,
  ⟨4566192,4792041⟩,
  ⟨4565611,4791485⟩,
  ⟨4565031,4790929⟩,
  ⟨4564452,4790375⟩,
  ⟨4563874,4789821⟩,
  ⟨4563296,4789268⟩,
  ⟨4562719,4788715⟩,
  ⟨4562143,4788163⟩,
  ⟨4561567,4787612⟩,
  ⟨4560993,4787062⟩,
  ⟨4560419,4786512⟩,
  ⟨4559845,4785963⟩,
  ⟨4559273,4785415⟩,
  ⟨4558701,4784867⟩,
  ⟨4558129,4784320⟩
]

theorem screenA114500Block00704_00736 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00704 screenA114500Boundary00736 screenA114500Rows00704_00736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 704 screenA114500Rows00704_00736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows00736_00768 : List CellEndpoint := [
  ⟨4557559,4783774⟩,
  ⟨4556989,4783228⟩,
  ⟨4556420,4782684⟩,
  ⟨4555852,4782139⟩,
  ⟨4555284,4781596⟩,
  ⟨4554717,4781053⟩,
  ⟨4554151,4780511⟩,
  ⟨4553585,4779969⟩,
  ⟨4553020,4779428⟩,
  ⟨4552456,4778888⟩,
  ⟨4551893,4778349⟩,
  ⟨4551330,4777810⟩,
  ⟨4550768,4777272⟩,
  ⟨4550206,4776734⟩,
  ⟨4549645,4776197⟩,
  ⟨4549085,4775661⟩,
  ⟨4548526,4775126⟩,
  ⟨4547967,4774591⟩,
  ⟨4547409,4774056⟩,
  ⟨4546852,4773523⟩,
  ⟨4546295,4772990⟩,
  ⟨4545739,4772458⟩,
  ⟨4545184,4771926⟩,
  ⟨4544629,4771395⟩,
  ⟨4544075,4770865⟩,
  ⟨4543522,4770335⟩,
  ⟨4542969,4769806⟩,
  ⟨4542417,4769278⟩,
  ⟨4541866,4768750⟩,
  ⟨4541315,4768223⟩,
  ⟨4540765,4767696⟩,
  ⟨4540216,4767170⟩
]

theorem screenA114500Block00736_00768 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00736 screenA114500Boundary00768 screenA114500Rows00736_00768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 736 screenA114500Rows00736_00768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows00768_00800 : List CellEndpoint := [
  ⟨4539667,4766645⟩,
  ⟨4539119,4766121⟩,
  ⟨4538571,4765597⟩,
  ⟨4538025,4765073⟩,
  ⟨4537479,4764551⟩,
  ⟨4536933,4764028⟩,
  ⟨4536388,4763507⟩,
  ⟨4535844,4762986⟩,
  ⟨4535300,4762466⟩,
  ⟨4534758,4761946⟩,
  ⟨4534215,4761427⟩,
  ⟨4533674,4760909⟩,
  ⟨4533133,4760391⟩,
  ⟨4532592,4759874⟩,
  ⟨4532052,4759357⟩,
  ⟨4531513,4758841⟩,
  ⟨4530975,4758326⟩,
  ⟨4530437,4757811⟩,
  ⟨4529900,4757297⟩,
  ⟨4529363,4756784⟩,
  ⟨4528827,4756271⟩,
  ⟨4528292,4755758⟩,
  ⟨4527757,4755247⟩,
  ⟨4527223,4754735⟩,
  ⟨4526689,4754225⟩,
  ⟨4526156,4753715⟩,
  ⟨4525624,4753206⟩,
  ⟨4525093,4752697⟩,
  ⟨4524561,4752189⟩,
  ⟨4524031,4751681⟩,
  ⟨4523501,4751174⟩,
  ⟨4522972,4750668⟩
]

theorem screenA114500Block00768_00800 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00768 screenA114500Boundary00800 screenA114500Rows00768_00800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 768 screenA114500Rows00768_00800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows00800_00832 : List CellEndpoint := [
  ⟨4522443,4750162⟩,
  ⟨4521915,4749657⟩,
  ⟨4521388,4749152⟩,
  ⟨4520861,4748648⟩,
  ⟨4520335,4748144⟩,
  ⟨4519809,4747641⟩,
  ⟨4519284,4747139⟩,
  ⟨4518760,4746637⟩,
  ⟨4518236,4746136⟩,
  ⟨4517712,4745635⟩,
  ⟨4517190,4745135⟩,
  ⟨4516668,4744636⟩,
  ⟨4516146,4744137⟩,
  ⟨4515625,4743638⟩,
  ⟨4515105,4743141⟩,
  ⟨4514585,4742643⟩,
  ⟨4514066,4742147⟩,
  ⟨4513547,4741651⟩,
  ⟨4513029,4741155⟩,
  ⟨4512512,4740660⟩,
  ⟨4511995,4740166⟩,
  ⟨4511479,4739672⟩,
  ⟨4510963,4739178⟩,
  ⟨4510448,4738686⟩,
  ⟨4509933,4738193⟩,
  ⟨4509419,4737702⟩,
  ⟨4508906,4737210⟩,
  ⟨4508393,4736720⟩,
  ⟨4507881,4736230⟩,
  ⟨4507369,4735740⟩,
  ⟨4506858,4735251⟩,
  ⟨4506347,4734763⟩
]

theorem screenA114500Block00800_00832 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00800 screenA114500Boundary00832 screenA114500Rows00800_00832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 800 screenA114500Rows00800_00832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows00832_00864 : List CellEndpoint := [
  ⟨4505837,4734275⟩,
  ⟨4505328,4733788⟩,
  ⟨4504819,4733301⟩,
  ⟨4504311,4732815⟩,
  ⟨4503803,4732329⟩,
  ⟨4503295,4731844⟩,
  ⟨4502789,4731359⟩,
  ⟨4502283,4730875⟩,
  ⟨4501777,4730391⟩,
  ⟨4501272,4729908⟩,
  ⟨4500767,4729426⟩,
  ⟨4500263,4728944⟩,
  ⟨4499760,4728462⟩,
  ⟨4499257,4727981⟩,
  ⟨4498755,4727501⟩,
  ⟨4498253,4727021⟩,
  ⟨4497752,4726542⟩,
  ⟨4497251,4726063⟩,
  ⟨4496751,4725584⟩,
  ⟨4496251,4725106⟩,
  ⟨4495752,4724629⟩,
  ⟨4495254,4724152⟩,
  ⟨4494755,4723676⟩,
  ⟨4494258,4723200⟩,
  ⟨4493761,4722725⟩,
  ⟨4493265,4722250⟩,
  ⟨4492769,4721776⟩,
  ⟨4492273,4721302⟩,
  ⟨4491778,4720829⟩,
  ⟨4491284,4720356⟩,
  ⟨4490790,4719884⟩,
  ⟨4490297,4719412⟩
]

theorem screenA114500Block00832_00864 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00832 screenA114500Boundary00864 screenA114500Rows00832_00864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 832 screenA114500Rows00832_00864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows00864_00896 : List CellEndpoint := [
  ⟨4489804,4718941⟩,
  ⟨4489312,4718470⟩,
  ⟨4488820,4718000⟩,
  ⟨4488329,4717531⟩,
  ⟨4487838,4717061⟩,
  ⟨4487348,4716593⟩,
  ⟨4486858,4716124⟩,
  ⟨4486369,4715657⟩,
  ⟨4485881,4715189⟩,
  ⟨4485392,4714723⟩,
  ⟨4484905,4714256⟩,
  ⟨4484418,4713791⟩,
  ⟨4483931,4713325⟩,
  ⟨4483445,4712861⟩,
  ⟨4482959,4712396⟩,
  ⟨4482474,4711933⟩,
  ⟨4481990,4711469⟩,
  ⟨4481505,4711006⟩,
  ⟨4481022,4710544⟩,
  ⟨4480539,4710082⟩,
  ⟨4480056,4709621⟩,
  ⟨4479574,4709160⟩,
  ⟨4479092,4708699⟩,
  ⟨4478611,4708240⟩,
  ⟨4478131,4707780⟩,
  ⟨4477651,4707321⟩,
  ⟨4477171,4706862⟩,
  ⟨4476692,4706404⟩,
  ⟨4476213,4705947⟩,
  ⟨4475735,4705490⟩,
  ⟨4475257,4705033⟩,
  ⟨4474780,4704577⟩
]

theorem screenA114500Block00864_00896 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00864 screenA114500Boundary00896 screenA114500Rows00864_00896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 864 screenA114500Rows00864_00896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows00896_00928 : List CellEndpoint := [
  ⟨4474303,4704121⟩,
  ⟨4473827,4703666⟩,
  ⟨4473352,4703211⟩,
  ⟨4472876,4702757⟩,
  ⟨4472402,4702303⟩,
  ⟨4471927,4701850⟩,
  ⟨4471453,4701397⟩,
  ⟨4470980,4700944⟩,
  ⟨4470507,4700492⟩,
  ⟨4470035,4700041⟩,
  ⟨4469563,4699590⟩,
  ⟨4469092,4699139⟩,
  ⟨4468621,4698689⟩,
  ⟨4468150,4698239⟩,
  ⟨4467680,4697790⟩,
  ⟨4467211,4697341⟩,
  ⟨4466741,4696893⟩,
  ⟨4466273,4696445⟩,
  ⟨4465805,4695998⟩,
  ⟨4465337,4695551⟩,
  ⟨4464870,4695104⟩,
  ⟨4464403,4694658⟩,
  ⟨4463937,4694212⟩,
  ⟨4463471,4693767⟩,
  ⟨4463006,4693322⟩,
  ⟨4462541,4692878⟩,
  ⟨4462076,4692434⟩,
  ⟨4461612,4691991⟩,
  ⟨4461149,4691548⟩,
  ⟨4460686,4691105⟩,
  ⟨4460223,4690663⟩,
  ⟨4459761,4690222⟩
]

theorem screenA114500Block00896_00928 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00896 screenA114500Boundary00928 screenA114500Rows00896_00928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 896 screenA114500Rows00896_00928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows00928_00960 : List CellEndpoint := [
  ⟨4459299,4689780⟩,
  ⟨4458838,4689340⟩,
  ⟨4458377,4688899⟩,
  ⟨4457917,4688459⟩,
  ⟨4457457,4688020⟩,
  ⟨4456998,4687581⟩,
  ⟨4456539,4687142⟩,
  ⟨4456080,4686704⟩,
  ⟨4455622,4686266⟩,
  ⟨4455164,4685829⟩,
  ⟨4454707,4685392⟩,
  ⟨4454250,4684956⟩,
  ⟨4453794,4684520⟩,
  ⟨4453338,4684084⟩,
  ⟨4452883,4683649⟩,
  ⟨4452428,4683214⟩,
  ⟨4451973,4682780⟩,
  ⟨4451519,4682346⟩,
  ⟨4451065,4681912⟩,
  ⟨4450612,4681479⟩,
  ⟨4450159,4681046⟩,
  ⟨4449707,4680614⟩,
  ⟨4449255,4680182⟩,
  ⟨4448803,4679751⟩,
  ⟨4448352,4679320⟩,
  ⟨4447902,4678889⟩,
  ⟨4447451,4678459⟩,
  ⟨4447002,4678030⟩,
  ⟨4446552,4677600⟩,
  ⟨4446103,4677171⟩,
  ⟨4445655,4676743⟩,
  ⟨4445207,4676315⟩
]

theorem screenA114500Block00928_00960 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00928 screenA114500Boundary00960 screenA114500Rows00928_00960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 928 screenA114500Rows00928_00960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows00960_00992 : List CellEndpoint := [
  ⟨4444759,4675887⟩,
  ⟨4444312,4675460⟩,
  ⟨4443865,4675033⟩,
  ⟨4443419,4674606⟩,
  ⟨4442973,4674180⟩,
  ⟨4442527,4673755⟩,
  ⟨4442082,4673330⟩,
  ⟨4441637,4672905⟩,
  ⟨4441193,4672480⟩,
  ⟨4440749,4672056⟩,
  ⟨4440306,4671633⟩,
  ⟨4439863,4671209⟩,
  ⟨4439420,4670787⟩,
  ⟨4438978,4670364⟩,
  ⟨4438536,4669942⟩,
  ⟨4438095,4669521⟩,
  ⟨4437654,4669099⟩,
  ⟨4437213,4668678⟩,
  ⟨4436773,4668258⟩,
  ⟨4436333,4667838⟩,
  ⟨4435894,4667418⟩,
  ⟨4435455,4666999⟩,
  ⟨4435017,4666580⟩,
  ⟨4434579,4666162⟩,
  ⟨4434141,4665744⟩,
  ⟨4433704,4665326⟩,
  ⟨4433267,4664909⟩,
  ⟨4432830,4664492⟩,
  ⟨4432394,4664075⟩,
  ⟨4431958,4663659⟩,
  ⟨4431523,4663243⟩,
  ⟨4431088,4662828⟩
]

theorem screenA114500Block00960_00992 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00960 screenA114500Boundary00992 screenA114500Rows00960_00992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 960 screenA114500Rows00960_00992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows00992_01024 : List CellEndpoint := [
  ⟨4430654,4662413⟩,
  ⟨4430220,4661998⟩,
  ⟨4429786,4661584⟩,
  ⟨4429353,4661170⟩,
  ⟨4428920,4660757⟩,
  ⟨4428487,4660344⟩,
  ⟨4428055,4659931⟩,
  ⟨4427623,4659519⟩,
  ⟨4427192,4659107⟩,
  ⟨4426761,4658695⟩,
  ⟨4426331,4658284⟩,
  ⟨4425900,4657873⟩,
  ⟨4425471,4657463⟩,
  ⟨4425041,4657053⟩,
  ⟨4424612,4656643⟩,
  ⟨4424184,4656234⟩,
  ⟨4423756,4655825⟩,
  ⟨4423328,4655416⟩,
  ⟨4422900,4655008⟩,
  ⟨4422473,4654600⟩,
  ⟨4422047,4654193⟩,
  ⟨4421620,4653786⟩,
  ⟨4421194,4653379⟩,
  ⟨4420769,4652973⟩,
  ⟨4420344,4652567⟩,
  ⟨4419919,4652161⟩,
  ⟨4419495,4651756⟩,
  ⟨4419071,4651351⟩,
  ⟨4418647,4650947⟩,
  ⟨4418224,4650543⟩,
  ⟨4417801,4650139⟩,
  ⟨4417378,4649735⟩
]

theorem screenA114500Block00992_01024 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00992 screenA114500Boundary01024 screenA114500Rows00992_01024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 992 screenA114500Rows00992_01024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows00512_00576 : List CellEndpoint := screenA114500Rows00512_00544++screenA114500Rows00544_00576
theorem screenA114500Block00512_00576 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00512 screenA114500Boundary00576 screenA114500Rows00512_00576 :=
  screenA114500Block00512_00544.append screenA114500Block00544_00576

def screenA114500Rows00576_00640 : List CellEndpoint := screenA114500Rows00576_00608++screenA114500Rows00608_00640
theorem screenA114500Block00576_00640 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00576 screenA114500Boundary00640 screenA114500Rows00576_00640 :=
  screenA114500Block00576_00608.append screenA114500Block00608_00640

def screenA114500Rows00512_00640 : List CellEndpoint := screenA114500Rows00512_00576++screenA114500Rows00576_00640
theorem screenA114500Block00512_00640 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00512 screenA114500Boundary00640 screenA114500Rows00512_00640 :=
  screenA114500Block00512_00576.append screenA114500Block00576_00640

def screenA114500Rows00640_00704 : List CellEndpoint := screenA114500Rows00640_00672++screenA114500Rows00672_00704
theorem screenA114500Block00640_00704 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00640 screenA114500Boundary00704 screenA114500Rows00640_00704 :=
  screenA114500Block00640_00672.append screenA114500Block00672_00704

def screenA114500Rows00704_00768 : List CellEndpoint := screenA114500Rows00704_00736++screenA114500Rows00736_00768
theorem screenA114500Block00704_00768 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00704 screenA114500Boundary00768 screenA114500Rows00704_00768 :=
  screenA114500Block00704_00736.append screenA114500Block00736_00768

def screenA114500Rows00640_00768 : List CellEndpoint := screenA114500Rows00640_00704++screenA114500Rows00704_00768
theorem screenA114500Block00640_00768 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00640 screenA114500Boundary00768 screenA114500Rows00640_00768 :=
  screenA114500Block00640_00704.append screenA114500Block00704_00768

def screenA114500Rows00512_00768 : List CellEndpoint := screenA114500Rows00512_00640++screenA114500Rows00640_00768
theorem screenA114500Block00512_00768 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00512 screenA114500Boundary00768 screenA114500Rows00512_00768 :=
  screenA114500Block00512_00640.append screenA114500Block00640_00768

def screenA114500Rows00768_00832 : List CellEndpoint := screenA114500Rows00768_00800++screenA114500Rows00800_00832
theorem screenA114500Block00768_00832 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00768 screenA114500Boundary00832 screenA114500Rows00768_00832 :=
  screenA114500Block00768_00800.append screenA114500Block00800_00832

def screenA114500Rows00832_00896 : List CellEndpoint := screenA114500Rows00832_00864++screenA114500Rows00864_00896
theorem screenA114500Block00832_00896 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00832 screenA114500Boundary00896 screenA114500Rows00832_00896 :=
  screenA114500Block00832_00864.append screenA114500Block00864_00896

def screenA114500Rows00768_00896 : List CellEndpoint := screenA114500Rows00768_00832++screenA114500Rows00832_00896
theorem screenA114500Block00768_00896 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00768 screenA114500Boundary00896 screenA114500Rows00768_00896 :=
  screenA114500Block00768_00832.append screenA114500Block00832_00896

def screenA114500Rows00896_00960 : List CellEndpoint := screenA114500Rows00896_00928++screenA114500Rows00928_00960
theorem screenA114500Block00896_00960 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00896 screenA114500Boundary00960 screenA114500Rows00896_00960 :=
  screenA114500Block00896_00928.append screenA114500Block00928_00960

def screenA114500Rows00960_01024 : List CellEndpoint := screenA114500Rows00960_00992++screenA114500Rows00992_01024
theorem screenA114500Block00960_01024 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00960 screenA114500Boundary01024 screenA114500Rows00960_01024 :=
  screenA114500Block00960_00992.append screenA114500Block00992_01024

def screenA114500Rows00896_01024 : List CellEndpoint := screenA114500Rows00896_00960++screenA114500Rows00960_01024
theorem screenA114500Block00896_01024 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00896 screenA114500Boundary01024 screenA114500Rows00896_01024 :=
  screenA114500Block00896_00960.append screenA114500Block00960_01024

def screenA114500Rows00768_01024 : List CellEndpoint := screenA114500Rows00768_00896++screenA114500Rows00896_01024
theorem screenA114500Block00768_01024 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00768 screenA114500Boundary01024 screenA114500Rows00768_01024 :=
  screenA114500Block00768_00896.append screenA114500Block00896_01024

def screenA114500Rows00512_01024 : List CellEndpoint := screenA114500Rows00512_00768++screenA114500Rows00768_01024
theorem screenA114500Block00512_01024 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00512 screenA114500Boundary01024 screenA114500Rows00512_01024 :=
  screenA114500Block00512_00768.append screenA114500Block00768_01024

end V8.RealModel.ScreenGrid
