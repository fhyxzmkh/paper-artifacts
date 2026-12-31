import V8Math.ScreenA213700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA213700Rows00512_00544 : List CellEndpoint := [
  ⟨4841028,5055672⟩,
  ⟨4840254,5054927⟩,
  ⟨4839482,5054184⟩,
  ⟨4838710,5053442⟩,
  ⟨4837941,5052701⟩,
  ⟨4837172,5051962⟩,
  ⟨4836405,5051224⟩,
  ⟨4835640,5050487⟩,
  ⟨4834875,5049752⟩,
  ⟨4834112,5049017⟩,
  ⟨4833351,5048285⟩,
  ⟨4832590,5047553⟩,
  ⟨4831831,5046823⟩,
  ⟨4831074,5046094⟩,
  ⟨4830318,5045367⟩,
  ⟨4829563,5044640⟩,
  ⟨4828809,5043915⟩,
  ⟨4828057,5043191⟩,
  ⟨4827306,5042469⟩,
  ⟨4826556,5041748⟩,
  ⟨4825808,5041028⟩,
  ⟨4825061,5040309⟩,
  ⟨4824315,5039592⟩,
  ⟨4823570,5038875⟩,
  ⟨4822827,5038160⟩,
  ⟨4822085,5037447⟩,
  ⟨4821344,5036734⟩,
  ⟨4820605,5036023⟩,
  ⟨4819867,5035313⟩,
  ⟨4819130,5034604⟩,
  ⟨4818394,5033896⟩,
  ⟨4817660,5033190⟩
]

theorem screenA213700Block00512_00544 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00512 screenA213700Boundary00544 screenA213700Rows00512_00544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 512 screenA213700Rows00512_00544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows00544_00576 : List CellEndpoint := [
  ⟨4816927,5032485⟩,
  ⟨4816195,5031781⟩,
  ⟨4815464,5031078⟩,
  ⟨4814734,5030376⟩,
  ⟨4814006,5029676⟩,
  ⟨4813279,5028977⟩,
  ⟨4812553,5028279⟩,
  ⟨4811829,5027582⟩,
  ⟨4811106,5026886⟩,
  ⟨4810383,5026192⟩,
  ⟨4809662,5025498⟩,
  ⟨4808943,5024806⟩,
  ⟨4808224,5024115⟩,
  ⟨4807507,5023425⟩,
  ⟨4806791,5022737⟩,
  ⟨4806076,5022049⟩,
  ⟨4805362,5021363⟩,
  ⟨4804649,5020677⟩,
  ⟨4803938,5019993⟩,
  ⟨4803227,5019310⟩,
  ⟨4802518,5018628⟩,
  ⟨4801810,5017947⟩,
  ⟨4801103,5017268⟩,
  ⟨4800398,5016589⟩,
  ⟨4799693,5015912⟩,
  ⟨4798990,5015235⟩,
  ⟨4798287,5014560⟩,
  ⟨4797586,5013886⟩,
  ⟨4796886,5013213⟩,
  ⟨4796187,5012541⟩,
  ⟨4795490,5011870⟩,
  ⟨4794793,5011200⟩
]

theorem screenA213700Block00544_00576 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00544 screenA213700Boundary00576 screenA213700Rows00544_00576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 544 screenA213700Rows00544_00576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows00576_00608 : List CellEndpoint := [
  ⟨4794098,5010532⟩,
  ⟨4793403,5009864⟩,
  ⟨4792710,5009198⟩,
  ⟨4792018,5008532⟩,
  ⟨4791326,5007868⟩,
  ⟨4790636,5007204⟩,
  ⟨4789948,5006542⟩,
  ⟨4789260,5005881⟩,
  ⟨4788573,5005221⟩,
  ⟨4787887,5004561⟩,
  ⟨4787203,5003903⟩,
  ⟨4786519,5003246⟩,
  ⟨4785837,5002590⟩,
  ⟨4785155,5001935⟩,
  ⟨4784475,5001281⟩,
  ⟨4783796,5000628⟩,
  ⟨4783118,4999977⟩,
  ⟨4782441,4999326⟩,
  ⟨4781765,4998676⟩,
  ⟨4781089,4998027⟩,
  ⟨4780416,4997379⟩,
  ⟨4779743,4996732⟩,
  ⟨4779071,4996087⟩,
  ⟨4778400,4995442⟩,
  ⟨4777730,4994798⟩,
  ⟨4777061,4994155⟩,
  ⟨4776393,4993513⟩,
  ⟨4775727,4992872⟩,
  ⟨4775061,4992233⟩,
  ⟨4774396,4991594⟩,
  ⟨4773732,4990956⟩,
  ⟨4773070,4990319⟩
]

theorem screenA213700Block00576_00608 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00576 screenA213700Boundary00608 screenA213700Rows00576_00608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 576 screenA213700Rows00576_00608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows00608_00640 : List CellEndpoint := [
  ⟨4772408,4989683⟩,
  ⟨4771747,4989048⟩,
  ⟨4771087,4988414⟩,
  ⟨4770429,4987781⟩,
  ⟨4769771,4987149⟩,
  ⟨4769114,4986518⟩,
  ⟨4768458,4985888⟩,
  ⟨4767804,4985258⟩,
  ⟨4767150,4984630⟩,
  ⟨4766497,4984003⟩,
  ⟨4765845,4983376⟩,
  ⟨4765194,4982751⟩,
  ⟨4764544,4982126⟩,
  ⟨4763895,4981503⟩,
  ⟨4763247,4980880⟩,
  ⟨4762600,4980258⟩,
  ⟨4761954,4979638⟩,
  ⟨4761309,4979018⟩,
  ⟨4760665,4978399⟩,
  ⟨4760022,4977781⟩,
  ⟨4759379,4977164⟩,
  ⟨4758738,4976547⟩,
  ⟨4758098,4975932⟩,
  ⟨4757458,4975318⟩,
  ⟨4756820,4974704⟩,
  ⟨4756182,4974092⟩,
  ⟨4755545,4973480⟩,
  ⟨4754909,4972869⟩,
  ⟨4754275,4972259⟩,
  ⟨4753641,4971650⟩,
  ⟨4753008,4971042⟩,
  ⟨4752376,4970435⟩
]

theorem screenA213700Block00608_00640 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00608 screenA213700Boundary00640 screenA213700Rows00608_00640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 608 screenA213700Rows00608_00640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows00640_00672 : List CellEndpoint := [
  ⟨4751744,4969828⟩,
  ⟨4751114,4969223⟩,
  ⟨4750485,4968618⟩,
  ⟨4749856,4968015⟩,
  ⟨4749229,4967412⟩,
  ⟨4748602,4966810⟩,
  ⟨4747976,4966209⟩,
  ⟨4747351,4965608⟩,
  ⟨4746727,4965009⟩,
  ⟨4746104,4964410⟩,
  ⟨4745482,4963813⟩,
  ⟨4744860,4963216⟩,
  ⟨4744240,4962620⟩,
  ⟨4743620,4962025⟩,
  ⟨4743001,4961430⟩,
  ⟨4742384,4960837⟩,
  ⟨4741767,4960244⟩,
  ⟨4741150,4959652⟩,
  ⟨4740535,4959061⟩,
  ⟨4739921,4958471⟩,
  ⟨4739307,4957882⟩,
  ⟨4738694,4957293⟩,
  ⟨4738083,4956706⟩,
  ⟨4737471,4956119⟩,
  ⟨4736861,4955533⟩,
  ⟨4736252,4954948⟩,
  ⟨4735643,4954363⟩,
  ⟨4735036,4953780⟩,
  ⟨4734429,4953197⟩,
  ⟨4733823,4952615⟩,
  ⟨4733218,4952034⟩,
  ⟨4732614,4951454⟩
]

theorem screenA213700Block00640_00672 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00640 screenA213700Boundary00672 screenA213700Rows00640_00672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 640 screenA213700Rows00640_00672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows00672_00704 : List CellEndpoint := [
  ⟨4732010,4950874⟩,
  ⟨4731407,4950295⟩,
  ⟨4730806,4949717⟩,
  ⟨4730205,4949140⟩,
  ⟨4729604,4948564⟩,
  ⟨4729005,4947988⟩,
  ⟨4728406,4947413⟩,
  ⟨4727809,4946839⟩,
  ⟨4727212,4946266⟩,
  ⟨4726616,4945694⟩,
  ⟨4726020,4945122⟩,
  ⟨4725426,4944551⟩,
  ⟨4724832,4943981⟩,
  ⟨4724239,4943412⟩,
  ⟨4723647,4942843⟩,
  ⟨4723055,4942276⟩,
  ⟨4722465,4941708⟩,
  ⟨4721875,4941142⟩,
  ⟨4721286,4940577⟩,
  ⟨4720698,4940012⟩,
  ⟨4720110,4939448⟩,
  ⟨4719524,4938885⟩,
  ⟨4718938,4938322⟩,
  ⟨4718353,4937761⟩,
  ⟨4717769,4937200⟩,
  ⟨4717185,4936639⟩,
  ⟨4716602,4936080⟩,
  ⟨4716020,4935521⟩,
  ⟨4715439,4934963⟩,
  ⟨4714858,4934406⟩,
  ⟨4714279,4933849⟩,
  ⟨4713700,4933293⟩
]

theorem screenA213700Block00672_00704 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00672 screenA213700Boundary00704 screenA213700Rows00672_00704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 672 screenA213700Rows00672_00704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows00704_00736 : List CellEndpoint := [
  ⟨4713122,4932738⟩,
  ⟨4712544,4932184⟩,
  ⟨4711967,4931630⟩,
  ⟨4711391,4931078⟩,
  ⟨4710816,4930525⟩,
  ⟨4710242,4929974⟩,
  ⟨4709668,4929423⟩,
  ⟨4709095,4928873⟩,
  ⟨4708523,4928324⟩,
  ⟨4707951,4927775⟩,
  ⟨4707381,4927227⟩,
  ⟨4706810,4926680⟩,
  ⟨4706241,4926134⟩,
  ⟨4705673,4925588⟩,
  ⟨4705105,4925043⟩,
  ⟨4704538,4924499⟩,
  ⟨4703971,4923955⟩,
  ⟨4703406,4923412⟩,
  ⟨4702841,4922870⟩,
  ⟨4702276,4922328⟩,
  ⟨4701713,4921788⟩,
  ⟨4701150,4921247⟩,
  ⟨4700588,4920708⟩,
  ⟨4700027,4920169⟩,
  ⟨4699466,4919631⟩,
  ⟨4698906,4919094⟩,
  ⟨4698347,4918557⟩,
  ⟨4697788,4918021⟩,
  ⟨4697230,4917486⟩,
  ⟨4696673,4916951⟩,
  ⟨4696117,4916417⟩,
  ⟨4695561,4915884⟩
]

theorem screenA213700Block00704_00736 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00704 screenA213700Boundary00736 screenA213700Rows00704_00736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 704 screenA213700Rows00704_00736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows00736_00768 : List CellEndpoint := [
  ⟨4695006,4915351⟩,
  ⟨4694451,4914819⟩,
  ⟨4693898,4914288⟩,
  ⟨4693345,4913757⟩,
  ⟨4692792,4913227⟩,
  ⟨4692241,4912698⟩,
  ⟨4691690,4912169⟩,
  ⟨4691140,4911641⟩,
  ⟨4690590,4911113⟩,
  ⟨4690041,4910587⟩,
  ⟨4689493,4910061⟩,
  ⟨4688945,4909535⟩,
  ⟨4688399,4909011⟩,
  ⟨4687852,4908486⟩,
  ⟨4687307,4907963⟩,
  ⟨4686762,4907440⟩,
  ⟨4686218,4906918⟩,
  ⟨4685674,4906396⟩,
  ⟨4685131,4905876⟩,
  ⟨4684589,4905355⟩,
  ⟨4684047,4904836⟩,
  ⟨4683507,4904317⟩,
  ⟨4682966,4903798⟩,
  ⟨4682427,4903281⟩,
  ⟨4681888,4902764⟩,
  ⟨4681349,4902247⟩,
  ⟨4680812,4901731⟩,
  ⟨4680275,4901216⟩,
  ⟨4679738,4900702⟩,
  ⟨4679203,4900188⟩,
  ⟨4678668,4899674⟩,
  ⟨4678133,4899162⟩
]

theorem screenA213700Block00736_00768 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00736 screenA213700Boundary00768 screenA213700Rows00736_00768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 736 screenA213700Rows00736_00768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows00768_00800 : List CellEndpoint := [
  ⟨4677600,4898650⟩,
  ⟨4677066,4898138⟩,
  ⟨4676534,4897627⟩,
  ⟨4676002,4897117⟩,
  ⟨4675471,4896607⟩,
  ⟨4674940,4896098⟩,
  ⟨4674410,4895590⟩,
  ⟨4673881,4895082⟩,
  ⟨4673352,4894575⟩,
  ⟨4672824,4894068⟩,
  ⟨4672296,4893562⟩,
  ⟨4671770,4893057⟩,
  ⟨4671243,4892552⟩,
  ⟨4670718,4892048⟩,
  ⟨4670193,4891545⟩,
  ⟨4669668,4891042⟩,
  ⟨4669145,4890539⟩,
  ⟨4668621,4890037⟩,
  ⟨4668099,4889536⟩,
  ⟨4667577,4889036⟩,
  ⟨4667056,4888535⟩,
  ⟨4666535,4888036⟩,
  ⟨4666015,4887537⟩,
  ⟨4665495,4887039⟩,
  ⟨4664976,4886541⟩,
  ⟨4664458,4886044⟩,
  ⟨4663940,4885548⟩,
  ⟨4663423,4885052⟩,
  ⟨4662907,4884556⟩,
  ⟨4662391,4884061⟩,
  ⟨4661875,4883567⟩,
  ⟨4661361,4883073⟩
]

theorem screenA213700Block00768_00800 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00768 screenA213700Boundary00800 screenA213700Rows00768_00800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 768 screenA213700Rows00768_00800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows00800_00832 : List CellEndpoint := [
  ⟨4660846,4882580⟩,
  ⟨4660333,4882088⟩,
  ⟨4659820,4881596⟩,
  ⟨4659308,4881105⟩,
  ⟨4658796,4880614⟩,
  ⟨4658285,4880123⟩,
  ⟨4657774,4879634⟩,
  ⟨4657264,4879145⟩,
  ⟨4656754,4878656⟩,
  ⟨4656245,4878168⟩,
  ⟨4655737,4877681⟩,
  ⟨4655229,4877194⟩,
  ⟨4654722,4876707⟩,
  ⟨4654216,4876222⟩,
  ⟨4653710,4875736⟩,
  ⟨4653204,4875252⟩,
  ⟨4652699,4874768⟩,
  ⟨4652195,4874284⟩,
  ⟨4651691,4873801⟩,
  ⟨4651188,4873318⟩,
  ⟨4650685,4872836⟩,
  ⟨4650183,4872355⟩,
  ⟨4649682,4871874⟩,
  ⟨4649181,4871394⟩,
  ⟨4648680,4870914⟩,
  ⟨4648181,4870435⟩,
  ⟨4647681,4869956⟩,
  ⟨4647183,4869478⟩,
  ⟨4646684,4869000⟩,
  ⟨4646187,4868523⟩,
  ⟨4645690,4868047⟩,
  ⟨4645193,4867571⟩
]

theorem screenA213700Block00800_00832 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00800 screenA213700Boundary00832 screenA213700Rows00800_00832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 800 screenA213700Rows00800_00832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows00832_00864 : List CellEndpoint := [
  ⟨4644697,4867095⟩,
  ⟨4644202,4866620⟩,
  ⟨4643707,4866146⟩,
  ⟨4643213,4865672⟩,
  ⟨4642719,4865198⟩,
  ⟨4642225,4864725⟩,
  ⟨4641733,4864253⟩,
  ⟨4641241,4863781⟩,
  ⟨4640749,4863310⟩,
  ⟨4640258,4862839⟩,
  ⟨4639767,4862369⟩,
  ⟨4639277,4861899⟩,
  ⟨4638788,4861430⟩,
  ⟨4638299,4860961⟩,
  ⟨4637810,4860493⟩,
  ⟨4637322,4860025⟩,
  ⟨4636835,4859558⟩,
  ⟨4636348,4859091⟩,
  ⟨4635862,4858625⟩,
  ⟨4635376,4858159⟩,
  ⟨4634891,4857694⟩,
  ⟨4634406,4857229⟩,
  ⟨4633922,4856765⟩,
  ⟨4633438,4856301⟩,
  ⟨4632955,4855838⟩,
  ⟨4632472,4855376⟩,
  ⟨4631990,4854913⟩,
  ⟨4631508,4854452⟩,
  ⟨4631027,4853991⟩,
  ⟨4630546,4853530⟩,
  ⟨4630066,4853070⟩,
  ⟨4629587,4852610⟩
]

theorem screenA213700Block00832_00864 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00832 screenA213700Boundary00864 screenA213700Rows00832_00864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 832 screenA213700Rows00832_00864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows00864_00896 : List CellEndpoint := [
  ⟨4629108,4852151⟩,
  ⟨4628629,4851692⟩,
  ⟨4628151,4851234⟩,
  ⟨4627673,4850776⟩,
  ⟨4627196,4850319⟩,
  ⟨4626720,4849862⟩,
  ⟨4626244,4849406⟩,
  ⟨4625768,4848950⟩,
  ⟨4625293,4848495⟩,
  ⟨4624818,4848040⟩,
  ⟨4624344,4847586⟩,
  ⟨4623871,4847132⟩,
  ⟨4623398,4846678⟩,
  ⟨4622925,4846225⟩,
  ⟨4622453,4845773⟩,
  ⟨4621981,4845321⟩,
  ⟨4621510,4844870⟩,
  ⟨4621040,4844419⟩,
  ⟨4620569,4843968⟩,
  ⟨4620100,4843518⟩,
  ⟨4619631,4843068⟩,
  ⟨4619162,4842619⟩,
  ⟨4618694,4842171⟩,
  ⟨4618226,4841722⟩,
  ⟨4617759,4841275⟩,
  ⟨4617292,4840827⟩,
  ⟨4616826,4840381⟩,
  ⟨4616360,4839934⟩,
  ⟨4615895,4839488⟩,
  ⟨4615430,4839043⟩,
  ⟨4614966,4838598⟩,
  ⟨4614502,4838154⟩
]

theorem screenA213700Block00864_00896 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00864 screenA213700Boundary00896 screenA213700Rows00864_00896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 864 screenA213700Rows00864_00896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows00896_00928 : List CellEndpoint := [
  ⟨4614038,4837710⟩,
  ⟨4613575,4837266⟩,
  ⟨4613113,4836823⟩,
  ⟨4612651,4836380⟩,
  ⟨4612190,4835938⟩,
  ⟨4611729,4835496⟩,
  ⟨4611268,4835055⟩,
  ⟨4610808,4834614⟩,
  ⟨4610348,4834174⟩,
  ⟨4609889,4833734⟩,
  ⟨4609430,4833294⟩,
  ⟨4608972,4832855⟩,
  ⟨4608514,4832417⟩,
  ⟨4608057,4831979⟩,
  ⟨4607600,4831541⟩,
  ⟨4607144,4831104⟩,
  ⟨4606688,4830667⟩,
  ⟨4606232,4830230⟩,
  ⟨4605777,4829794⟩,
  ⟨4605323,4829359⟩,
  ⟨4604869,4828924⟩,
  ⟨4604415,4828489⟩,
  ⟨4603962,4828055⟩,
  ⟨4603509,4827621⟩,
  ⟨4603057,4827188⟩,
  ⟨4602605,4826755⟩,
  ⟨4602153,4826323⟩,
  ⟨4601702,4825891⟩,
  ⟨4601252,4825459⟩,
  ⟨4600802,4825028⟩,
  ⟨4600352,4824597⟩,
  ⟨4599903,4824167⟩
]

theorem screenA213700Block00896_00928 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00896 screenA213700Boundary00928 screenA213700Rows00896_00928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 896 screenA213700Rows00896_00928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows00928_00960 : List CellEndpoint := [
  ⟨4599454,4823737⟩,
  ⟨4599006,4823308⟩,
  ⟨4598558,4822879⟩,
  ⟨4598111,4822450⟩,
  ⟨4597664,4822022⟩,
  ⟨4597217,4821594⟩,
  ⟨4596771,4821167⟩,
  ⟨4596326,4820740⟩,
  ⟨4595880,4820314⟩,
  ⟨4595436,4819887⟩,
  ⟨4594991,4819462⟩,
  ⟨4594547,4819037⟩,
  ⟨4594104,4818612⟩,
  ⟨4593661,4818187⟩,
  ⟨4593218,4817764⟩,
  ⟨4592776,4817340⟩,
  ⟨4592334,4816917⟩,
  ⟨4591893,4816494⟩,
  ⟨4591452,4816072⟩,
  ⟨4591011,4815650⟩,
  ⟨4590571,4815229⟩,
  ⟨4590132,4814807⟩,
  ⟨4589693,4814387⟩,
  ⟨4589254,4813967⟩,
  ⟨4588815,4813547⟩,
  ⟨4588377,4813127⟩,
  ⟨4587940,4812708⟩,
  ⟨4587503,4812290⟩,
  ⟨4587066,4811871⟩,
  ⟨4586630,4811454⟩,
  ⟨4586194,4811036⟩,
  ⟨4585759,4810619⟩
]

theorem screenA213700Block00928_00960 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00928 screenA213700Boundary00960 screenA213700Rows00928_00960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 928 screenA213700Rows00928_00960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows00960_00992 : List CellEndpoint := [
  ⟨4585324,4810203⟩,
  ⟨4584889,4809786⟩,
  ⟨4584455,4809371⟩,
  ⟨4584021,4808955⟩,
  ⟨4583588,4808540⟩,
  ⟨4583155,4808126⟩,
  ⟨4582722,4807711⟩,
  ⟨4582290,4807297⟩,
  ⟨4581858,4806884⟩,
  ⟨4581427,4806471⟩,
  ⟨4580996,4806058⟩,
  ⟨4580566,4805646⟩,
  ⟨4580135,4805234⟩,
  ⟨4579706,4804823⟩,
  ⟨4579276,4804412⟩,
  ⟨4578848,4804001⟩,
  ⟨4578419,4803591⟩,
  ⟨4577991,4803181⟩,
  ⟨4577563,4802771⟩,
  ⟨4577136,4802362⟩,
  ⟨4576709,4801953⟩,
  ⟨4576283,4801545⟩,
  ⟨4575857,4801137⟩,
  ⟨4575431,4800729⟩,
  ⟨4575006,4800322⟩,
  ⟨4574581,4799915⟩,
  ⟨4574156,4799509⟩,
  ⟨4573732,4799103⟩,
  ⟨4573308,4798697⟩,
  ⟨4572885,4798292⟩,
  ⟨4572462,4797887⟩,
  ⟨4572040,4797482⟩
]

theorem screenA213700Block00960_00992 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00960 screenA213700Boundary00992 screenA213700Rows00960_00992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 960 screenA213700Rows00960_00992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows00992_01024 : List CellEndpoint := [
  ⟨4571617,4797078⟩,
  ⟨4571196,4796674⟩,
  ⟨4570774,4796271⟩,
  ⟨4570353,4795868⟩,
  ⟨4569933,4795465⟩,
  ⟨4569512,4795063⟩,
  ⟨4569093,4794661⟩,
  ⟨4568673,4794259⟩,
  ⟨4568254,4793858⟩,
  ⟨4567835,4793457⟩,
  ⟨4567417,4793057⟩,
  ⟨4566999,4792657⟩,
  ⟨4566582,4792257⟩,
  ⟨4566165,4791858⟩,
  ⟨4565748,4791459⟩,
  ⟨4565331,4791060⟩,
  ⟨4564915,4790662⟩,
  ⟨4564500,4790264⟩,
  ⟨4564084,4789866⟩,
  ⟨4563670,4789469⟩,
  ⟨4563255,4789072⟩,
  ⟨4562841,4788676⟩,
  ⟨4562427,4788280⟩,
  ⟨4562014,4787884⟩,
  ⟨4561601,4787489⟩,
  ⟨4561188,4787094⟩,
  ⟨4560776,4786699⟩,
  ⟨4560364,4786305⟩,
  ⟨4559952,4785911⟩,
  ⟨4559541,4785517⟩,
  ⟨4559130,4785124⟩,
  ⟨4558720,4784731⟩
]

theorem screenA213700Block00992_01024 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00992 screenA213700Boundary01024 screenA213700Rows00992_01024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 992 screenA213700Rows00992_01024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows00512_00576 : List CellEndpoint := screenA213700Rows00512_00544++screenA213700Rows00544_00576
theorem screenA213700Block00512_00576 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00512 screenA213700Boundary00576 screenA213700Rows00512_00576 :=
  screenA213700Block00512_00544.append screenA213700Block00544_00576

def screenA213700Rows00576_00640 : List CellEndpoint := screenA213700Rows00576_00608++screenA213700Rows00608_00640
theorem screenA213700Block00576_00640 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00576 screenA213700Boundary00640 screenA213700Rows00576_00640 :=
  screenA213700Block00576_00608.append screenA213700Block00608_00640

def screenA213700Rows00512_00640 : List CellEndpoint := screenA213700Rows00512_00576++screenA213700Rows00576_00640
theorem screenA213700Block00512_00640 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00512 screenA213700Boundary00640 screenA213700Rows00512_00640 :=
  screenA213700Block00512_00576.append screenA213700Block00576_00640

def screenA213700Rows00640_00704 : List CellEndpoint := screenA213700Rows00640_00672++screenA213700Rows00672_00704
theorem screenA213700Block00640_00704 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00640 screenA213700Boundary00704 screenA213700Rows00640_00704 :=
  screenA213700Block00640_00672.append screenA213700Block00672_00704

def screenA213700Rows00704_00768 : List CellEndpoint := screenA213700Rows00704_00736++screenA213700Rows00736_00768
theorem screenA213700Block00704_00768 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00704 screenA213700Boundary00768 screenA213700Rows00704_00768 :=
  screenA213700Block00704_00736.append screenA213700Block00736_00768

def screenA213700Rows00640_00768 : List CellEndpoint := screenA213700Rows00640_00704++screenA213700Rows00704_00768
theorem screenA213700Block00640_00768 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00640 screenA213700Boundary00768 screenA213700Rows00640_00768 :=
  screenA213700Block00640_00704.append screenA213700Block00704_00768

def screenA213700Rows00512_00768 : List CellEndpoint := screenA213700Rows00512_00640++screenA213700Rows00640_00768
theorem screenA213700Block00512_00768 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00512 screenA213700Boundary00768 screenA213700Rows00512_00768 :=
  screenA213700Block00512_00640.append screenA213700Block00640_00768

def screenA213700Rows00768_00832 : List CellEndpoint := screenA213700Rows00768_00800++screenA213700Rows00800_00832
theorem screenA213700Block00768_00832 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00768 screenA213700Boundary00832 screenA213700Rows00768_00832 :=
  screenA213700Block00768_00800.append screenA213700Block00800_00832

def screenA213700Rows00832_00896 : List CellEndpoint := screenA213700Rows00832_00864++screenA213700Rows00864_00896
theorem screenA213700Block00832_00896 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00832 screenA213700Boundary00896 screenA213700Rows00832_00896 :=
  screenA213700Block00832_00864.append screenA213700Block00864_00896

def screenA213700Rows00768_00896 : List CellEndpoint := screenA213700Rows00768_00832++screenA213700Rows00832_00896
theorem screenA213700Block00768_00896 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00768 screenA213700Boundary00896 screenA213700Rows00768_00896 :=
  screenA213700Block00768_00832.append screenA213700Block00832_00896

def screenA213700Rows00896_00960 : List CellEndpoint := screenA213700Rows00896_00928++screenA213700Rows00928_00960
theorem screenA213700Block00896_00960 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00896 screenA213700Boundary00960 screenA213700Rows00896_00960 :=
  screenA213700Block00896_00928.append screenA213700Block00928_00960

def screenA213700Rows00960_01024 : List CellEndpoint := screenA213700Rows00960_00992++screenA213700Rows00992_01024
theorem screenA213700Block00960_01024 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00960 screenA213700Boundary01024 screenA213700Rows00960_01024 :=
  screenA213700Block00960_00992.append screenA213700Block00992_01024

def screenA213700Rows00896_01024 : List CellEndpoint := screenA213700Rows00896_00960++screenA213700Rows00960_01024
theorem screenA213700Block00896_01024 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00896 screenA213700Boundary01024 screenA213700Rows00896_01024 :=
  screenA213700Block00896_00960.append screenA213700Block00960_01024

def screenA213700Rows00768_01024 : List CellEndpoint := screenA213700Rows00768_00896++screenA213700Rows00896_01024
theorem screenA213700Block00768_01024 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00768 screenA213700Boundary01024 screenA213700Rows00768_01024 :=
  screenA213700Block00768_00896.append screenA213700Block00896_01024

def screenA213700Rows00512_01024 : List CellEndpoint := screenA213700Rows00512_00768++screenA213700Rows00768_01024
theorem screenA213700Block00512_01024 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00512 screenA213700Boundary01024 screenA213700Rows00512_01024 :=
  screenA213700Block00512_00768.append screenA213700Block00768_01024

end V8.RealModel.ScreenGrid
