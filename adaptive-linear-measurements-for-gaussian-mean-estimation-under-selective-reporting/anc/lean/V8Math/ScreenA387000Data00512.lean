import V8Math.ScreenA387000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA387000Rows00512_00544 : List CellEndpoint := [
  ⟨4964858,5174703⟩,
  ⟨4964102,5173974⟩,
  ⟨4963348,5173247⟩,
  ⟨4962594,5172521⟩,
  ⟨4961842,5171796⟩,
  ⟨4961092,5171073⟩,
  ⟨4960343,5170351⟩,
  ⟨4959595,5169630⟩,
  ⟨4958848,5168910⟩,
  ⟨4958103,5168192⟩,
  ⟨4957359,5167475⟩,
  ⟨4956617,5166759⟩,
  ⟨4955875,5166045⟩,
  ⟨4955135,5165332⟩,
  ⟨4954397,5164620⟩,
  ⟨4953659,5163909⟩,
  ⟨4952923,5163200⟩,
  ⟨4952189,5162492⟩,
  ⟨4951455,5161785⟩,
  ⟨4950723,5161079⟩,
  ⟨4949992,5160375⟩,
  ⟨4949262,5159672⟩,
  ⟨4948534,5158970⟩,
  ⟨4947807,5158269⟩,
  ⟨4947081,5157570⟩,
  ⟨4946356,5156871⟩,
  ⟨4945633,5156174⟩,
  ⟨4944911,5155478⟩,
  ⟨4944190,5154784⟩,
  ⟨4943470,5154090⟩,
  ⟨4942752,5153398⟩,
  ⟨4942035,5152707⟩
]

theorem screenA387000Block00512_00544 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00512 screenA387000Boundary00544 screenA387000Rows00512_00544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 512 screenA387000Rows00512_00544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows00544_00576 : List CellEndpoint := [
  ⟨4941319,5152017⟩,
  ⟨4940604,5151328⟩,
  ⟨4939890,5150641⟩,
  ⟨4939178,5149954⟩,
  ⟨4938467,5149269⟩,
  ⟨4937757,5148585⟩,
  ⟨4937048,5147902⟩,
  ⟨4936341,5147221⟩,
  ⟨4935634,5146540⟩,
  ⟨4934929,5145861⟩,
  ⟨4934225,5145182⟩,
  ⟨4933522,5144505⟩,
  ⟨4932820,5143829⟩,
  ⟨4932120,5143155⟩,
  ⟨4931421,5142481⟩,
  ⟨4930722,5141808⟩,
  ⟨4930025,5141137⟩,
  ⟨4929329,5140466⟩,
  ⟨4928635,5139797⟩,
  ⟨4927941,5139129⟩,
  ⟨4927249,5138462⟩,
  ⟨4926557,5137796⟩,
  ⟨4925867,5137131⟩,
  ⟨4925178,5136467⟩,
  ⟨4924490,5135805⟩,
  ⟨4923803,5135143⟩,
  ⟨4923118,5134483⟩,
  ⟨4922433,5133823⟩,
  ⟨4921750,5133165⟩,
  ⟨4921067,5132508⟩,
  ⟨4920386,5131851⟩,
  ⟨4919706,5131196⟩
]

theorem screenA387000Block00544_00576 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00544 screenA387000Boundary00576 screenA387000Rows00544_00576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 544 screenA387000Rows00544_00576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows00576_00608 : List CellEndpoint := [
  ⟨4919027,5130542⟩,
  ⟨4918349,5129889⟩,
  ⟨4917672,5129237⟩,
  ⟨4916996,5128586⟩,
  ⟨4916321,5127936⟩,
  ⟨4915647,5127288⟩,
  ⟨4914975,5126640⟩,
  ⟨4914303,5125993⟩,
  ⟨4913633,5125347⟩,
  ⟨4912963,5124703⟩,
  ⟨4912295,5124059⟩,
  ⟨4911628,5123416⟩,
  ⟨4910961,5122775⟩,
  ⟨4910296,5122134⟩,
  ⟨4909632,5121494⟩,
  ⟨4908969,5120856⟩,
  ⟨4908307,5120218⟩,
  ⟨4907646,5119582⟩,
  ⟨4906986,5118946⟩,
  ⟨4906326,5118311⟩,
  ⟨4905668,5117678⟩,
  ⟨4905012,5117045⟩,
  ⟨4904356,5116414⟩,
  ⟨4903701,5115783⟩,
  ⟨4903047,5115153⟩,
  ⟨4902394,5114525⟩,
  ⟨4901742,5113897⟩,
  ⟨4901091,5113270⟩,
  ⟨4900441,5112644⟩,
  ⟨4899792,5112020⟩,
  ⟨4899144,5111396⟩,
  ⟨4898497,5110773⟩
]

theorem screenA387000Block00576_00608 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00576 screenA387000Boundary00608 screenA387000Rows00576_00608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 576 screenA387000Rows00576_00608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows00608_00640 : List CellEndpoint := [
  ⟨4897851,5110151⟩,
  ⟨4897206,5109530⟩,
  ⟨4896562,5108910⟩,
  ⟨4895919,5108291⟩,
  ⟨4895277,5107673⟩,
  ⟨4894636,5107055⟩,
  ⟨4893996,5106439⟩,
  ⟨4893357,5105824⟩,
  ⟨4892718,5105209⟩,
  ⟨4892081,5104596⟩,
  ⟨4891445,5103983⟩,
  ⟨4890809,5103372⟩,
  ⟨4890175,5102761⟩,
  ⟨4889542,5102151⟩,
  ⟨4888909,5101542⟩,
  ⟨4888277,5100934⟩,
  ⟨4887647,5100327⟩,
  ⟨4887017,5099721⟩,
  ⟨4886388,5099116⟩,
  ⟨4885760,5098511⟩,
  ⟨4885134,5097908⟩,
  ⟨4884508,5097305⟩,
  ⟨4883882,5096704⟩,
  ⟨4883258,5096103⟩,
  ⟨4882635,5095503⟩,
  ⟨4882013,5094904⟩,
  ⟨4881391,5094306⟩,
  ⟨4880771,5093709⟩,
  ⟨4880151,5093112⟩,
  ⟨4879532,5092517⟩,
  ⟨4878914,5091922⟩,
  ⟨4878297,5091328⟩
]

theorem screenA387000Block00608_00640 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00608 screenA387000Boundary00640 screenA387000Rows00608_00640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 608 screenA387000Rows00608_00640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows00640_00672 : List CellEndpoint := [
  ⟨4877681,5090735⟩,
  ⟨4877066,5090143⟩,
  ⟨4876452,5089552⟩,
  ⟨4875838,5088962⟩,
  ⟨4875226,5088372⟩,
  ⟨4874614,5087784⟩,
  ⟨4874004,5087196⟩,
  ⟨4873394,5086609⟩,
  ⟨4872785,5086023⟩,
  ⟨4872176,5085437⟩,
  ⟨4871569,5084853⟩,
  ⟨4870963,5084269⟩,
  ⟨4870357,5083687⟩,
  ⟨4869752,5083105⟩,
  ⟨4869149,5082524⟩,
  ⟨4868546,5081943⟩,
  ⟨4867943,5081364⟩,
  ⟨4867342,5080785⟩,
  ⟨4866742,5080207⟩,
  ⟨4866142,5079630⟩,
  ⟨4865543,5079054⟩,
  ⟨4864945,5078479⟩,
  ⟨4864348,5077904⟩,
  ⟨4863752,5077331⟩,
  ⟨4863156,5076758⟩,
  ⟨4862562,5076186⟩,
  ⟨4861968,5075614⟩,
  ⟨4861375,5075044⟩,
  ⟨4860783,5074474⟩,
  ⟨4860191,5073905⟩,
  ⟨4859601,5073337⟩,
  ⟨4859011,5072769⟩
]

theorem screenA387000Block00640_00672 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00640 screenA387000Boundary00672 screenA387000Rows00640_00672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 640 screenA387000Rows00640_00672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows00672_00704 : List CellEndpoint := [
  ⟨4858422,5072203⟩,
  ⟨4857834,5071637⟩,
  ⟨4857247,5071072⟩,
  ⟨4856660,5070508⟩,
  ⟨4856075,5069944⟩,
  ⟨4855490,5069381⟩,
  ⟨4854906,5068820⟩,
  ⟨4854322,5068258⟩,
  ⟨4853740,5067698⟩,
  ⟨4853158,5067138⟩,
  ⟨4852577,5066579⟩,
  ⟨4851997,5066021⟩,
  ⟨4851418,5065464⟩,
  ⟨4850839,5064907⟩,
  ⟨4850261,5064352⟩,
  ⟨4849684,5063797⟩,
  ⟨4849108,5063242⟩,
  ⟨4848532,5062689⟩,
  ⟨4847958,5062136⟩,
  ⟨4847384,5061584⟩,
  ⟨4846811,5061032⟩,
  ⟨4846238,5060482⟩,
  ⟨4845667,5059932⟩,
  ⟨4845096,5059383⟩,
  ⟨4844526,5058834⟩,
  ⟨4843956,5058287⟩,
  ⟨4843388,5057740⟩,
  ⟨4842820,5057194⟩,
  ⟨4842253,5056648⟩,
  ⟨4841686,5056103⟩,
  ⟨4841120,5055559⟩,
  ⟨4840556,5055016⟩
]

theorem screenA387000Block00672_00704 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00672 screenA387000Boundary00704 screenA387000Rows00672_00704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 672 screenA387000Rows00672_00704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows00704_00736 : List CellEndpoint := [
  ⟨4839991,5054473⟩,
  ⟨4839428,5053932⟩,
  ⟨4838865,5053390⟩,
  ⟨4838303,5052850⟩,
  ⟨4837742,5052310⟩,
  ⟨4837182,5051771⟩,
  ⟨4836622,5051233⟩,
  ⟨4836063,5050695⟩,
  ⟨4835505,5050158⟩,
  ⟨4834947,5049622⟩,
  ⟨4834390,5049086⟩,
  ⟨4833834,5048552⟩,
  ⟨4833279,5048017⟩,
  ⟨4832724,5047484⟩,
  ⟨4832170,5046951⟩,
  ⟨4831617,5046419⟩,
  ⟨4831064,5045888⟩,
  ⟨4830512,5045357⟩,
  ⟨4829961,5044827⟩,
  ⟨4829411,5044298⟩,
  ⟨4828861,5043769⟩,
  ⟨4828312,5043241⟩,
  ⟨4827763,5042714⟩,
  ⟨4827216,5042187⟩,
  ⟨4826669,5041661⟩,
  ⟨4826123,5041136⟩,
  ⟨4825577,5040611⟩,
  ⟨4825032,5040088⟩,
  ⟨4824488,5039564⟩,
  ⟨4823944,5039042⟩,
  ⟨4823402,5038520⟩,
  ⟨4822859,5037998⟩
]

theorem screenA387000Block00704_00736 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00704 screenA387000Boundary00736 screenA387000Rows00704_00736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 704 screenA387000Rows00704_00736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows00736_00768 : List CellEndpoint := [
  ⟨4822318,5037478⟩,
  ⟨4821777,5036958⟩,
  ⟨4821237,5036439⟩,
  ⟨4820698,5035920⟩,
  ⟨4820159,5035402⟩,
  ⟨4819621,5034885⟩,
  ⟨4819083,5034368⟩,
  ⟨4818546,5033852⟩,
  ⟨4818010,5033336⟩,
  ⟨4817475,5032822⟩,
  ⟨4816940,5032307⟩,
  ⟨4816406,5031794⟩,
  ⟨4815873,5031281⟩,
  ⟨4815340,5030769⟩,
  ⟨4814808,5030257⟩,
  ⟨4814276,5029746⟩,
  ⟨4813745,5029236⟩,
  ⟨4813215,5028726⟩,
  ⟨4812686,5028217⟩,
  ⟨4812157,5027709⟩,
  ⟨4811628,5027201⟩,
  ⟨4811101,5026694⟩,
  ⟨4810574,5026187⟩,
  ⟨4810048,5025681⟩,
  ⟨4809522,5025176⟩,
  ⟨4808997,5024671⟩,
  ⟨4808472,5024167⟩,
  ⟨4807949,5023664⟩,
  ⟨4807425,5023161⟩,
  ⟨4806903,5022659⟩,
  ⟨4806381,5022157⟩,
  ⟨4805860,5021656⟩
]

theorem screenA387000Block00736_00768 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00736 screenA387000Boundary00768 screenA387000Rows00736_00768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 736 screenA387000Rows00736_00768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows00768_00800 : List CellEndpoint := [
  ⟨4805339,5021155⟩,
  ⟨4804819,5020656⟩,
  ⟨4804300,5020156⟩,
  ⟨4803781,5019658⟩,
  ⟨4803263,5019160⟩,
  ⟨4802745,5018662⟩,
  ⟨4802228,5018165⟩,
  ⟨4801712,5017669⟩,
  ⟨4801196,5017174⟩,
  ⟨4800681,5016679⟩,
  ⟨4800167,5016184⟩,
  ⟨4799653,5015690⟩,
  ⟨4799140,5015197⟩,
  ⟨4798627,5014704⟩,
  ⟨4798115,5014212⟩,
  ⟨4797604,5013721⟩,
  ⟨4797093,5013230⟩,
  ⟨4796583,5012739⟩,
  ⟨4796073,5012250⟩,
  ⟨4795564,5011760⟩,
  ⟨4795056,5011272⟩,
  ⟨4794548,5010784⟩,
  ⟨4794040,5010296⟩,
  ⟨4793534,5009809⟩,
  ⟨4793028,5009323⟩,
  ⟨4792522,5008837⟩,
  ⟨4792017,5008352⟩,
  ⟨4791513,5007867⟩,
  ⟨4791009,5007383⟩,
  ⟨4790506,5006900⟩,
  ⟨4790004,5006417⟩,
  ⟨4789502,5005935⟩
]

theorem screenA387000Block00768_00800 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00768 screenA387000Boundary00800 screenA387000Rows00768_00800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 768 screenA387000Rows00768_00800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows00800_00832 : List CellEndpoint := [
  ⟨4789000,5005453⟩,
  ⟨4788499,5004971⟩,
  ⟨4787999,5004491⟩,
  ⟨4787499,5004011⟩,
  ⟨4787000,5003531⟩,
  ⟨4786502,5003052⟩,
  ⟨4786004,5002574⟩,
  ⟨4785506,5002096⟩,
  ⟨4785010,5001618⟩,
  ⟨4784513,5001141⟩,
  ⟨4784018,5000665⟩,
  ⟨4783523,5000189⟩,
  ⟨4783028,4999714⟩,
  ⟨4782534,4999240⟩,
  ⟨4782041,4998765⟩,
  ⟨4781548,4998292⟩,
  ⟨4781055,4997819⟩,
  ⟨4780564,4997346⟩,
  ⟨4780072,4996874⟩,
  ⟨4779582,4996403⟩,
  ⟨4779092,4995932⟩,
  ⟨4778602,4995462⟩,
  ⟨4778113,4994992⟩,
  ⟨4777624,4994523⟩,
  ⟨4777137,4994054⟩,
  ⟨4776649,4993586⟩,
  ⟨4776162,4993118⟩,
  ⟨4775676,4992651⟩,
  ⟨4775190,4992184⟩,
  ⟨4774705,4991718⟩,
  ⟨4774220,4991252⟩,
  ⟨4773736,4990787⟩
]

theorem screenA387000Block00800_00832 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00800 screenA387000Boundary00832 screenA387000Rows00800_00832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 800 screenA387000Rows00800_00832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows00832_00864 : List CellEndpoint := [
  ⟨4773253,4990323⟩,
  ⟨4772770,4989859⟩,
  ⟨4772287,4989395⟩,
  ⟨4771805,4988932⟩,
  ⟨4771324,4988469⟩,
  ⟨4770843,4988007⟩,
  ⟨4770362,4987546⟩,
  ⟨4769882,4987085⟩,
  ⟨4769403,4986625⟩,
  ⟨4768924,4986165⟩,
  ⟨4768446,4985705⟩,
  ⟨4767968,4985246⟩,
  ⟨4767491,4984788⟩,
  ⟨4767014,4984330⟩,
  ⟨4766538,4983872⟩,
  ⟨4766062,4983415⟩,
  ⟨4765587,4982959⟩,
  ⟨4765112,4982503⟩,
  ⟨4764638,4982048⟩,
  ⟨4764164,4981593⟩,
  ⟨4763691,4981138⟩,
  ⟨4763219,4980684⟩,
  ⟨4762746,4980231⟩,
  ⟨4762275,4979778⟩,
  ⟨4761804,4979325⟩,
  ⟨4761333,4978873⟩,
  ⟨4760863,4978422⟩,
  ⟨4760393,4977971⟩,
  ⟨4759924,4977520⟩,
  ⟨4759456,4977070⟩,
  ⟨4758988,4976621⟩,
  ⟨4758520,4976172⟩
]

theorem screenA387000Block00832_00864 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00832 screenA387000Boundary00864 screenA387000Rows00832_00864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 832 screenA387000Rows00832_00864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows00864_00896 : List CellEndpoint := [
  ⟨4758053,4975723⟩,
  ⟨4757586,4975275⟩,
  ⟨4757120,4974827⟩,
  ⟨4756655,4974380⟩,
  ⟨4756190,4973934⟩,
  ⟨4755725,4973487⟩,
  ⟨4755261,4973042⟩,
  ⟨4754797,4972596⟩,
  ⟨4754334,4972152⟩,
  ⟨4753872,4971707⟩,
  ⟨4753409,4971264⟩,
  ⟨4752948,4970820⟩,
  ⟨4752487,4970377⟩,
  ⟨4752026,4969935⟩,
  ⟨4751566,4969493⟩,
  ⟨4751106,4969051⟩,
  ⟨4750647,4968610⟩,
  ⟨4750188,4968170⟩,
  ⟨4749730,4967730⟩,
  ⟨4749272,4967290⟩,
  ⟨4748814,4966851⟩,
  ⟨4748357,4966412⟩,
  ⟨4747901,4965974⟩,
  ⟨4747445,4965536⟩,
  ⟨4746990,4965099⟩,
  ⟨4746535,4964662⟩,
  ⟨4746080,4964226⟩,
  ⟨4745626,4963790⟩,
  ⟨4745173,4963354⟩,
  ⟨4744720,4962919⟩,
  ⟨4744267,4962485⟩,
  ⟨4743815,4962050⟩
]

theorem screenA387000Block00864_00896 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00864 screenA387000Boundary00896 screenA387000Rows00864_00896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 864 screenA387000Rows00864_00896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows00896_00928 : List CellEndpoint := [
  ⟨4743363,4961617⟩,
  ⟨4742912,4961184⟩,
  ⟨4742461,4960751⟩,
  ⟨4742011,4960318⟩,
  ⟨4741561,4959886⟩,
  ⟨4741111,4959455⟩,
  ⟨4740662,4959024⟩,
  ⟨4740214,4958593⟩,
  ⟨4739766,4958163⟩,
  ⟨4739318,4957734⟩,
  ⟨4738871,4957304⟩,
  ⟨4738425,4956875⟩,
  ⟨4737978,4956447⟩,
  ⟨4737533,4956019⟩,
  ⟨4737087,4955592⟩,
  ⟨4736643,4955165⟩,
  ⟨4736198,4954738⟩,
  ⟨4735754,4954312⟩,
  ⟨4735311,4953886⟩,
  ⟨4734868,4953461⟩,
  ⟨4734425,4953036⟩,
  ⟨4733983,4952611⟩,
  ⟨4733541,4952187⟩,
  ⟨4733100,4951763⟩,
  ⟨4732659,4951340⟩,
  ⟨4732219,4950918⟩,
  ⟨4731779,4950495⟩,
  ⟨4731339,4950073⟩,
  ⟨4730900,4949652⟩,
  ⟨4730461,4949231⟩,
  ⟨4730023,4948810⟩,
  ⟨4729585,4948390⟩
]

theorem screenA387000Block00896_00928 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00896 screenA387000Boundary00928 screenA387000Rows00896_00928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 896 screenA387000Rows00896_00928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows00928_00960 : List CellEndpoint := [
  ⟨4729148,4947970⟩,
  ⟨4728711,4947551⟩,
  ⟨4728275,4947132⟩,
  ⟨4727838,4946713⟩,
  ⟨4727403,4946295⟩,
  ⟨4726968,4945877⟩,
  ⟨4726533,4945460⟩,
  ⟨4726099,4945043⟩,
  ⟨4725665,4944626⟩,
  ⟨4725231,4944210⟩,
  ⟨4724798,4943795⟩,
  ⟨4724365,4943379⟩,
  ⟨4723933,4942965⟩,
  ⟨4723501,4942550⟩,
  ⟨4723070,4942136⟩,
  ⟨4722639,4941723⟩,
  ⟨4722209,4941309⟩,
  ⟨4721778,4940896⟩,
  ⟨4721349,4940484⟩,
  ⟨4720920,4940072⟩,
  ⟨4720491,4939660⟩,
  ⟨4720062,4939249⟩,
  ⟨4719634,4938839⟩,
  ⟨4719207,4938428⟩,
  ⟨4718779,4938018⟩,
  ⟨4718353,4937609⟩,
  ⟨4717926,4937199⟩,
  ⟨4717500,4936791⟩,
  ⟨4717075,4936382⟩,
  ⟨4716650,4935974⟩,
  ⟨4716225,4935566⟩,
  ⟨4715801,4935159⟩
]

theorem screenA387000Block00928_00960 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00928 screenA387000Boundary00960 screenA387000Rows00928_00960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 928 screenA387000Rows00928_00960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows00960_00992 : List CellEndpoint := [
  ⟨4715377,4934752⟩,
  ⟨4714953,4934346⟩,
  ⟨4714530,4933940⟩,
  ⟨4714107,4933534⟩,
  ⟨4713685,4933129⟩,
  ⟨4713263,4932724⟩,
  ⟨4712842,4932320⟩,
  ⟨4712420,4931916⟩,
  ⟨4712000,4931512⟩,
  ⟨4711579,4931109⟩,
  ⟨4711160,4930706⟩,
  ⟨4710740,4930303⟩,
  ⟨4710321,4929901⟩,
  ⟨4709902,4929499⟩,
  ⟨4709484,4929098⟩,
  ⟨4709066,4928697⟩,
  ⟨4708648,4928296⟩,
  ⟨4708231,4927896⟩,
  ⟨4707815,4927496⟩,
  ⟨4707398,4927096⟩,
  ⟨4706982,4926697⟩,
  ⟨4706567,4926299⟩,
  ⟨4706151,4925900⟩,
  ⟨4705737,4925502⟩,
  ⟨4705322,4925105⟩,
  ⟨4704908,4924707⟩,
  ⟨4704495,4924310⟩,
  ⟨4704081,4923914⟩,
  ⟨4703669,4923518⟩,
  ⟨4703256,4923122⟩,
  ⟨4702844,4922727⟩,
  ⟨4702432,4922332⟩
]

theorem screenA387000Block00960_00992 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00960 screenA387000Boundary00992 screenA387000Rows00960_00992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 960 screenA387000Rows00960_00992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows00992_01024 : List CellEndpoint := [
  ⟨4702021,4921937⟩,
  ⟨4701610,4921543⟩,
  ⟨4701199,4921149⟩,
  ⟨4700789,4920755⟩,
  ⟨4700379,4920362⟩,
  ⟨4699970,4919969⟩,
  ⟨4699561,4919577⟩,
  ⟨4699152,4919185⟩,
  ⟨4698744,4918793⟩,
  ⟨4698336,4918402⟩,
  ⟨4697928,4918011⟩,
  ⟨4697521,4917620⟩,
  ⟨4697114,4917230⟩,
  ⟨4696708,4916840⟩,
  ⟨4696302,4916450⟩,
  ⟨4695896,4916061⟩,
  ⟨4695491,4915672⟩,
  ⟨4695086,4915284⟩,
  ⟨4694681,4914896⟩,
  ⟨4694277,4914508⟩,
  ⟨4693873,4914120⟩,
  ⟨4693470,4913733⟩,
  ⟨4693067,4913347⟩,
  ⟨4692664,4912960⟩,
  ⟨4692261,4912574⟩,
  ⟨4691859,4912189⟩,
  ⟨4691458,4911803⟩,
  ⟨4691056,4911418⟩,
  ⟨4690655,4911034⟩,
  ⟨4690255,4910649⟩,
  ⟨4689855,4910265⟩,
  ⟨4689455,4909882⟩
]

theorem screenA387000Block00992_01024 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00992 screenA387000Boundary01024 screenA387000Rows00992_01024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 992 screenA387000Rows00992_01024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows00512_00576 : List CellEndpoint := screenA387000Rows00512_00544++screenA387000Rows00544_00576
theorem screenA387000Block00512_00576 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00512 screenA387000Boundary00576 screenA387000Rows00512_00576 :=
  screenA387000Block00512_00544.append screenA387000Block00544_00576

def screenA387000Rows00576_00640 : List CellEndpoint := screenA387000Rows00576_00608++screenA387000Rows00608_00640
theorem screenA387000Block00576_00640 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00576 screenA387000Boundary00640 screenA387000Rows00576_00640 :=
  screenA387000Block00576_00608.append screenA387000Block00608_00640

def screenA387000Rows00512_00640 : List CellEndpoint := screenA387000Rows00512_00576++screenA387000Rows00576_00640
theorem screenA387000Block00512_00640 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00512 screenA387000Boundary00640 screenA387000Rows00512_00640 :=
  screenA387000Block00512_00576.append screenA387000Block00576_00640

def screenA387000Rows00640_00704 : List CellEndpoint := screenA387000Rows00640_00672++screenA387000Rows00672_00704
theorem screenA387000Block00640_00704 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00640 screenA387000Boundary00704 screenA387000Rows00640_00704 :=
  screenA387000Block00640_00672.append screenA387000Block00672_00704

def screenA387000Rows00704_00768 : List CellEndpoint := screenA387000Rows00704_00736++screenA387000Rows00736_00768
theorem screenA387000Block00704_00768 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00704 screenA387000Boundary00768 screenA387000Rows00704_00768 :=
  screenA387000Block00704_00736.append screenA387000Block00736_00768

def screenA387000Rows00640_00768 : List CellEndpoint := screenA387000Rows00640_00704++screenA387000Rows00704_00768
theorem screenA387000Block00640_00768 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00640 screenA387000Boundary00768 screenA387000Rows00640_00768 :=
  screenA387000Block00640_00704.append screenA387000Block00704_00768

def screenA387000Rows00512_00768 : List CellEndpoint := screenA387000Rows00512_00640++screenA387000Rows00640_00768
theorem screenA387000Block00512_00768 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00512 screenA387000Boundary00768 screenA387000Rows00512_00768 :=
  screenA387000Block00512_00640.append screenA387000Block00640_00768

def screenA387000Rows00768_00832 : List CellEndpoint := screenA387000Rows00768_00800++screenA387000Rows00800_00832
theorem screenA387000Block00768_00832 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00768 screenA387000Boundary00832 screenA387000Rows00768_00832 :=
  screenA387000Block00768_00800.append screenA387000Block00800_00832

def screenA387000Rows00832_00896 : List CellEndpoint := screenA387000Rows00832_00864++screenA387000Rows00864_00896
theorem screenA387000Block00832_00896 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00832 screenA387000Boundary00896 screenA387000Rows00832_00896 :=
  screenA387000Block00832_00864.append screenA387000Block00864_00896

def screenA387000Rows00768_00896 : List CellEndpoint := screenA387000Rows00768_00832++screenA387000Rows00832_00896
theorem screenA387000Block00768_00896 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00768 screenA387000Boundary00896 screenA387000Rows00768_00896 :=
  screenA387000Block00768_00832.append screenA387000Block00832_00896

def screenA387000Rows00896_00960 : List CellEndpoint := screenA387000Rows00896_00928++screenA387000Rows00928_00960
theorem screenA387000Block00896_00960 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00896 screenA387000Boundary00960 screenA387000Rows00896_00960 :=
  screenA387000Block00896_00928.append screenA387000Block00928_00960

def screenA387000Rows00960_01024 : List CellEndpoint := screenA387000Rows00960_00992++screenA387000Rows00992_01024
theorem screenA387000Block00960_01024 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00960 screenA387000Boundary01024 screenA387000Rows00960_01024 :=
  screenA387000Block00960_00992.append screenA387000Block00992_01024

def screenA387000Rows00896_01024 : List CellEndpoint := screenA387000Rows00896_00960++screenA387000Rows00960_01024
theorem screenA387000Block00896_01024 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00896 screenA387000Boundary01024 screenA387000Rows00896_01024 :=
  screenA387000Block00896_00960.append screenA387000Block00960_01024

def screenA387000Rows00768_01024 : List CellEndpoint := screenA387000Rows00768_00896++screenA387000Rows00896_01024
theorem screenA387000Block00768_01024 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00768 screenA387000Boundary01024 screenA387000Rows00768_01024 :=
  screenA387000Block00768_00896.append screenA387000Block00896_01024

def screenA387000Rows00512_01024 : List CellEndpoint := screenA387000Rows00512_00768++screenA387000Rows00768_01024
theorem screenA387000Block00512_01024 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00512 screenA387000Boundary01024 screenA387000Rows00512_01024 :=
  screenA387000Block00512_00768.append screenA387000Block00768_01024

end V8.RealModel.ScreenGrid
