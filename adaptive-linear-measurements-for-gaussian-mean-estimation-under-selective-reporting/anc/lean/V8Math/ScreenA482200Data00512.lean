import V8Math.ScreenA482200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA482200Rows00512_00544 : List CellEndpoint := [
  ⟨5009229,5217404⟩,
  ⟨5008479,5216681⟩,
  ⟨5007731,5215959⟩,
  ⟨5006984,5215239⟩,
  ⟨5006238,5214519⟩,
  ⟨5005494,5213801⟩,
  ⟨5004751,5213085⟩,
  ⟨5004009,5212370⟩,
  ⟨5003269,5211656⟩,
  ⟨5002530,5210943⟩,
  ⟨5001792,5210231⟩,
  ⟨5001056,5209521⟩,
  ⟨5000321,5208812⟩,
  ⟨4999587,5208105⟩,
  ⟨4998854,5207398⟩,
  ⟨4998123,5206693⟩,
  ⟨4997393,5205989⟩,
  ⟨4996665,5205286⟩,
  ⟨4995937,5204585⟩,
  ⟨4995211,5203885⟩,
  ⟨4994486,5203186⟩,
  ⟨4993763,5202488⟩,
  ⟨4993040,5201792⟩,
  ⟨4992319,5201096⟩,
  ⟨4991599,5200402⟩,
  ⟨4990881,5199709⟩,
  ⟨4990163,5199018⟩,
  ⟨4989447,5198327⟩,
  ⟨4988732,5197638⟩,
  ⟨4988019,5196950⟩,
  ⟨4987306,5196263⟩,
  ⟨4986595,5195577⟩
]

theorem screenA482200Block00512_00544 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00512 screenA482200Boundary00544 screenA482200Rows00512_00544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 512 screenA482200Rows00512_00544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows00544_00576 : List CellEndpoint := [
  ⟨4985885,5194893⟩,
  ⟨4985176,5194209⟩,
  ⟨4984468,5193527⟩,
  ⟨4983762,5192846⟩,
  ⟨4983057,5192166⟩,
  ⟨4982353,5191487⟩,
  ⟨4981650,5190810⟩,
  ⟨4980948,5190133⟩,
  ⟨4980248,5189458⟩,
  ⟨4979549,5188784⟩,
  ⟨4978850,5188111⟩,
  ⟨4978153,5187439⟩,
  ⟨4977458,5186768⟩,
  ⟨4976763,5186099⟩,
  ⟨4976069,5185430⟩,
  ⟨4975377,5184763⟩,
  ⟨4974686,5184096⟩,
  ⟨4973996,5183431⟩,
  ⟨4973307,5182767⟩,
  ⟨4972619,5182104⟩,
  ⟨4971932,5181442⟩,
  ⟨4971247,5180782⟩,
  ⟨4970563,5180122⟩,
  ⟨4969879,5179463⟩,
  ⟨4969197,5178806⟩,
  ⟨4968516,5178149⟩,
  ⟨4967836,5177494⟩,
  ⟨4967157,5176840⟩,
  ⟨4966479,5176187⟩,
  ⟨4965803,5175534⟩,
  ⟨4965127,5174883⟩,
  ⟨4964453,5174233⟩
]

theorem screenA482200Block00544_00576 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00544 screenA482200Boundary00576 screenA482200Rows00544_00576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 544 screenA482200Rows00544_00576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows00576_00608 : List CellEndpoint := [
  ⟨4963779,5173584⟩,
  ⟨4963107,5172936⟩,
  ⟨4962436,5172289⟩,
  ⟨4961766,5171644⟩,
  ⟨4961096,5170999⟩,
  ⟨4960428,5170355⟩,
  ⟨4959761,5169712⟩,
  ⟨4959096,5169071⟩,
  ⟨4958431,5168430⟩,
  ⟨4957767,5167790⟩,
  ⟨4957104,5167152⟩,
  ⟨4956442,5166514⟩,
  ⟨4955782,5165877⟩,
  ⟨4955122,5165242⟩,
  ⟨4954464,5164607⟩,
  ⟨4953806,5163974⟩,
  ⟨4953150,5163341⟩,
  ⟨4952494,5162709⟩,
  ⟨4951840,5162079⟩,
  ⟨4951186,5161449⟩,
  ⟨4950534,5160820⟩,
  ⟨4949882,5160193⟩,
  ⟨4949232,5159566⟩,
  ⟨4948582,5158940⟩,
  ⟨4947934,5158316⟩,
  ⟨4947287,5157692⟩,
  ⟨4946640,5157069⟩,
  ⟨4945995,5156447⟩,
  ⟨4945350,5155826⟩,
  ⟨4944707,5155206⟩,
  ⟨4944064,5154588⟩,
  ⟨4943423,5153969⟩
]

theorem screenA482200Block00576_00608 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00576 screenA482200Boundary00608 screenA482200Rows00576_00608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 576 screenA482200Rows00576_00608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows00608_00640 : List CellEndpoint := [
  ⟨4942782,5153352⟩,
  ⟨4942143,5152736⟩,
  ⟨4941504,5152121⟩,
  ⟨4940867,5151507⟩,
  ⟨4940230,5150894⟩,
  ⟨4939594,5150281⟩,
  ⟨4938960,5149670⟩,
  ⟨4938326,5149059⟩,
  ⟨4937693,5148450⟩,
  ⟨4937061,5147841⟩,
  ⟨4936430,5147233⟩,
  ⟨4935800,5146626⟩,
  ⟨4935171,5146021⟩,
  ⟨4934543,5145416⟩,
  ⟨4933916,5144811⟩,
  ⟨4933290,5144208⟩,
  ⟨4932665,5143606⟩,
  ⟨4932040,5143005⟩,
  ⟨4931417,5142404⟩,
  ⟨4930794,5141804⟩,
  ⟨4930173,5141206⟩,
  ⟨4929552,5140608⟩,
  ⟨4928932,5140011⟩,
  ⟨4928313,5139415⟩,
  ⟨4927695,5138820⟩,
  ⟨4927078,5138225⟩,
  ⟨4926462,5137632⟩,
  ⟨4925847,5137039⟩,
  ⟨4925232,5136448⟩,
  ⟨4924619,5135857⟩,
  ⟨4924006,5135267⟩,
  ⟨4923395,5134678⟩
]

theorem screenA482200Block00608_00640 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00608 screenA482200Boundary00640 screenA482200Rows00608_00640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 608 screenA482200Rows00608_00640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows00640_00672 : List CellEndpoint := [
  ⟨4922784,5134090⟩,
  ⟨4922174,5133502⟩,
  ⟨4921565,5132916⟩,
  ⟨4920957,5132330⟩,
  ⟨4920349,5131745⟩,
  ⟨4919743,5131161⟩,
  ⟨4919137,5130578⟩,
  ⟨4918533,5129996⟩,
  ⟨4917929,5129414⟩,
  ⟨4917326,5128834⟩,
  ⟨4916724,5128254⟩,
  ⟨4916123,5127675⟩,
  ⟨4915522,5127097⟩,
  ⟨4914923,5126519⟩,
  ⟨4914324,5125943⟩,
  ⟨4913726,5125367⟩,
  ⟨4913129,5124792⟩,
  ⟨4912533,5124218⟩,
  ⟨4911938,5123645⟩,
  ⟨4911343,5123073⟩,
  ⟨4910749,5122501⟩,
  ⟨4910157,5121930⟩,
  ⟨4909565,5121360⟩,
  ⟨4908973,5120791⟩,
  ⟨4908383,5120223⟩,
  ⟨4907793,5119655⟩,
  ⟨4907205,5119088⟩,
  ⟨4906617,5118522⟩,
  ⟨4906030,5117957⟩,
  ⟨4905443,5117393⟩,
  ⟨4904858,5116829⟩,
  ⟨4904273,5116266⟩
]

theorem screenA482200Block00640_00672 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00640 screenA482200Boundary00672 screenA482200Rows00640_00672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 640 screenA482200Rows00640_00672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows00672_00704 : List CellEndpoint := [
  ⟨4903689,5115704⟩,
  ⟨4903106,5115143⟩,
  ⟨4902524,5114582⟩,
  ⟨4901943,5114022⟩,
  ⟨4901362,5113463⟩,
  ⟨4900782,5112905⟩,
  ⟨4900203,5112348⟩,
  ⟨4899625,5111791⟩,
  ⟨4899047,5111235⟩,
  ⟨4898471,5110680⟩,
  ⟨4897895,5110125⟩,
  ⟨4897319,5109572⟩,
  ⟨4896745,5109019⟩,
  ⟨4896171,5108467⟩,
  ⟨4895599,5107915⟩,
  ⟨4895027,5107365⟩,
  ⟨4894455,5106815⟩,
  ⟨4893885,5106266⟩,
  ⟨4893315,5105717⟩,
  ⟨4892746,5105169⟩,
  ⟨4892178,5104623⟩,
  ⟨4891610,5104076⟩,
  ⟨4891044,5103531⟩,
  ⟨4890478,5102986⟩,
  ⟨4889912,5102442⟩,
  ⟨4889348,5101899⟩,
  ⟨4888784,5101356⟩,
  ⟨4888221,5100814⟩,
  ⟨4887659,5100273⟩,
  ⟨4887098,5099733⟩,
  ⟨4886537,5099193⟩,
  ⟨4885977,5098654⟩
]

theorem screenA482200Block00672_00704 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00672 screenA482200Boundary00704 screenA482200Rows00672_00704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 672 screenA482200Rows00672_00704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows00704_00736 : List CellEndpoint := [
  ⟨4885417,5098116⟩,
  ⟨4884859,5097578⟩,
  ⟨4884301,5097042⟩,
  ⟨4883744,5096505⟩,
  ⟨4883188,5095970⟩,
  ⟨4882632,5095435⟩,
  ⟨4882077,5094901⟩,
  ⟨4881523,5094368⟩,
  ⟨4880970,5093835⟩,
  ⟨4880417,5093303⟩,
  ⟨4879865,5092772⟩,
  ⟨4879313,5092242⟩,
  ⟨4878763,5091712⟩,
  ⟨4878213,5091183⟩,
  ⟨4877664,5090654⟩,
  ⟨4877115,5090126⟩,
  ⟨4876567,5089599⟩,
  ⟨4876020,5089073⟩,
  ⟨4875474,5088547⟩,
  ⟨4874928,5088022⟩,
  ⟨4874383,5087498⟩,
  ⟨4873839,5086974⟩,
  ⟨4873295,5086451⟩,
  ⟨4872753,5085928⟩,
  ⟨4872210,5085407⟩,
  ⟨4871669,5084886⟩,
  ⟨4871128,5084365⟩,
  ⟨4870588,5083845⟩,
  ⟨4870048,5083326⟩,
  ⟨4869510,5082808⟩,
  ⟨4868971,5082290⟩,
  ⟨4868434,5081773⟩
]

theorem screenA482200Block00704_00736 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00704 screenA482200Boundary00736 screenA482200Rows00704_00736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 704 screenA482200Rows00704_00736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows00736_00768 : List CellEndpoint := [
  ⟨4867897,5081257⟩,
  ⟨4867361,5080741⟩,
  ⟨4866826,5080226⟩,
  ⟨4866291,5079711⟩,
  ⟨4865757,5079198⟩,
  ⟨4865223,5078684⟩,
  ⟨4864691,5078172⟩,
  ⟨4864159,5077660⟩,
  ⟨4863627,5077149⟩,
  ⟨4863096,5076638⟩,
  ⟨4862566,5076128⟩,
  ⟨4862037,5075619⟩,
  ⟨4861508,5075110⟩,
  ⟨4860980,5074602⟩,
  ⟨4860452,5074094⟩,
  ⟨4859925,5073588⟩,
  ⟨4859399,5073081⟩,
  ⟨4858874,5072576⟩,
  ⟨4858349,5072071⟩,
  ⟨4857825,5071566⟩,
  ⟨4857301,5071063⟩,
  ⟨4856778,5070560⟩,
  ⟨4856256,5070057⟩,
  ⟨4855734,5069555⟩,
  ⟨4855213,5069054⟩,
  ⟨4854692,5068553⟩,
  ⟨4854172,5068053⟩,
  ⟨4853653,5067554⟩,
  ⟨4853135,5067055⟩,
  ⟨4852617,5066557⟩,
  ⟨4852099,5066059⟩,
  ⟨4851583,5065562⟩
]

theorem screenA482200Block00736_00768 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00736 screenA482200Boundary00768 screenA482200Rows00736_00768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 736 screenA482200Rows00736_00768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows00768_00800 : List CellEndpoint := [
  ⟨4851067,5065066⟩,
  ⟨4850551,5064570⟩,
  ⟨4850036,5064075⟩,
  ⟨4849522,5063581⟩,
  ⟨4849009,5063087⟩,
  ⟨4848496,5062593⟩,
  ⟨4847983,5062100⟩,
  ⟨4847471,5061608⟩,
  ⟨4846960,5061117⟩,
  ⟨4846450,5060625⟩,
  ⟨4845940,5060135⟩,
  ⟨4845430,5059645⟩,
  ⟨4844922,5059156⟩,
  ⟨4844413,5058667⟩,
  ⟨4843906,5058179⟩,
  ⟨4843399,5057692⟩,
  ⟨4842893,5057205⟩,
  ⟨4842387,5056718⟩,
  ⟨4841882,5056232⟩,
  ⟨4841377,5055747⟩,
  ⟨4840873,5055263⟩,
  ⟨4840370,5054778⟩,
  ⟨4839867,5054295⟩,
  ⟨4839365,5053812⟩,
  ⟨4838863,5053330⟩,
  ⟨4838362,5052848⟩,
  ⟨4837862,5052367⟩,
  ⟨4837362,5051886⟩,
  ⟨4836863,5051406⟩,
  ⟨4836364,5050926⟩,
  ⟨4835866,5050447⟩,
  ⟨4835368,5049969⟩
]

theorem screenA482200Block00768_00800 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00768 screenA482200Boundary00800 screenA482200Rows00768_00800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 768 screenA482200Rows00768_00800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows00800_00832 : List CellEndpoint := [
  ⟨4834871,5049491⟩,
  ⟨4834375,5049014⟩,
  ⟨4833879,5048537⟩,
  ⟨4833384,5048061⟩,
  ⟨4832889,5047585⟩,
  ⟨4832395,5047110⟩,
  ⟨4831901,5046635⟩,
  ⟨4831408,5046161⟩,
  ⟨4830916,5045688⟩,
  ⟨4830424,5045215⟩,
  ⟨4829933,5044742⟩,
  ⟨4829442,5044270⟩,
  ⟨4828952,5043799⟩,
  ⟨4828462,5043328⟩,
  ⟨4827973,5042858⟩,
  ⟨4827484,5042388⟩,
  ⟨4826996,5041919⟩,
  ⟨4826509,5041451⟩,
  ⟨4826022,5040982⟩,
  ⟨4825536,5040515⟩,
  ⟨4825050,5040048⟩,
  ⟨4824565,5039581⟩,
  ⟨4824080,5039115⟩,
  ⟨4823596,5038650⟩,
  ⟨4823112,5038185⟩,
  ⟨4822629,5037721⟩,
  ⟨4822147,5037257⟩,
  ⟨4821665,5036793⟩,
  ⟨4821183,5036330⟩,
  ⟨4820702,5035868⟩,
  ⟨4820222,5035406⟩,
  ⟨4819742,5034945⟩
]

theorem screenA482200Block00800_00832 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00800 screenA482200Boundary00832 screenA482200Rows00800_00832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 800 screenA482200Rows00800_00832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows00832_00864 : List CellEndpoint := [
  ⟨4819263,5034484⟩,
  ⟨4818784,5034024⟩,
  ⟨4818306,5033564⟩,
  ⟨4817828,5033105⟩,
  ⟨4817351,5032646⟩,
  ⟨4816874,5032188⟩,
  ⟨4816398,5031730⟩,
  ⟨4815922,5031273⟩,
  ⟨4815447,5030816⟩,
  ⟨4814972,5030360⟩,
  ⟨4814498,5029905⟩,
  ⟨4814025,5029449⟩,
  ⟨4813552,5028995⟩,
  ⟨4813079,5028541⟩,
  ⟨4812607,5028087⟩,
  ⟨4812136,5027634⟩,
  ⟨4811665,5027181⟩,
  ⟨4811194,5026729⟩,
  ⟨4810724,5026277⟩,
  ⟨4810255,5025826⟩,
  ⟨4809786,5025375⟩,
  ⟨4809318,5024925⟩,
  ⟨4808850,5024475⟩,
  ⟨4808382,5024026⟩,
  ⟨4807915,5023577⟩,
  ⟨4807449,5023129⟩,
  ⟨4806983,5022681⟩,
  ⟨4806518,5022234⟩,
  ⟨4806053,5021787⟩,
  ⟨4805588,5021341⟩,
  ⟨4805124,5020895⟩,
  ⟨4804661,5020449⟩
]

theorem screenA482200Block00832_00864 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00832 screenA482200Boundary00864 screenA482200Rows00832_00864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 832 screenA482200Rows00832_00864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows00864_00896 : List CellEndpoint := [
  ⟨4804198,5020005⟩,
  ⟨4803736,5019560⟩,
  ⟨4803274,5019116⟩,
  ⟨4802812,5018673⟩,
  ⟨4802351,5018230⟩,
  ⟨4801891,5017787⟩,
  ⟨4801431,5017345⟩,
  ⟨4800971,5016904⟩,
  ⟨4800512,5016463⟩,
  ⟨4800054,5016022⟩,
  ⟨4799596,5015582⟩,
  ⟨4799138,5015142⟩,
  ⟨4798681,5014703⟩,
  ⟨4798225,5014264⟩,
  ⟨4797769,5013826⟩,
  ⟨4797313,5013388⟩,
  ⟨4796858,5012951⟩,
  ⟨4796403,5012514⟩,
  ⟨4795949,5012077⟩,
  ⟨4795495,5011641⟩,
  ⟨4795042,5011206⟩,
  ⟨4794589,5010771⟩,
  ⟨4794137,5010336⟩,
  ⟨4793685,5009902⟩,
  ⟨4793234,5009468⟩,
  ⟨4792783,5009035⟩,
  ⟨4792332,5008602⟩,
  ⟨4791882,5008170⟩,
  ⟨4791433,5007738⟩,
  ⟨4790984,5007306⟩,
  ⟨4790535,5006875⟩,
  ⟨4790087,5006445⟩
]

theorem screenA482200Block00864_00896 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00864 screenA482200Boundary00896 screenA482200Rows00864_00896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 864 screenA482200Rows00864_00896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows00896_00928 : List CellEndpoint := [
  ⟨4789639,5006015⟩,
  ⟨4789192,5005585⟩,
  ⟨4788745,5005156⟩,
  ⟨4788299,5004727⟩,
  ⟨4787853,5004299⟩,
  ⟨4787408,5003871⟩,
  ⟨4786963,5003443⟩,
  ⟨4786519,5003016⟩,
  ⟨4786075,5002590⟩,
  ⟨4785631,5002163⟩,
  ⟨4785188,5001738⟩,
  ⟨4784745,5001312⟩,
  ⟨4784303,5000888⟩,
  ⟨4783861,5000463⟩,
  ⟨4783420,5000039⟩,
  ⟨4782979,4999616⟩,
  ⟨4782539,4999193⟩,
  ⟨4782099,4998770⟩,
  ⟨4781659,4998348⟩,
  ⟨4781220,4997926⟩,
  ⟨4780781,4997505⟩,
  ⟨4780343,4997084⟩,
  ⟨4779906,4996663⟩,
  ⟨4779468,4996243⟩,
  ⟨4779031,4995823⟩,
  ⟨4778595,4995404⟩,
  ⟨4778159,4994985⟩,
  ⟨4777723,4994567⟩,
  ⟨4777288,4994149⟩,
  ⟨4776853,4993731⟩,
  ⟨4776419,4993314⟩,
  ⟨4775985,4992897⟩
]

theorem screenA482200Block00896_00928 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00896 screenA482200Boundary00928 screenA482200Rows00896_00928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 896 screenA482200Rows00896_00928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows00928_00960 : List CellEndpoint := [
  ⟨4775552,4992481⟩,
  ⟨4775119,4992065⟩,
  ⟨4774686,4991649⟩,
  ⟨4774254,4991234⟩,
  ⟨4773823,4990820⟩,
  ⟨4773391,4990405⟩,
  ⟨4772960,4989992⟩,
  ⟨4772530,4989578⟩,
  ⟨4772100,4989165⟩,
  ⟨4771670,4988753⟩,
  ⟨4771241,4988340⟩,
  ⟨4770813,4987929⟩,
  ⟨4770384,4987517⟩,
  ⟨4769956,4987106⟩,
  ⟨4769529,4986696⟩,
  ⟨4769102,4986285⟩,
  ⟨4768675,4985876⟩,
  ⟨4768249,4985466⟩,
  ⟨4767823,4985057⟩,
  ⟨4767398,4984649⟩,
  ⟨4766973,4984241⟩,
  ⟨4766548,4983833⟩,
  ⟨4766124,4983425⟩,
  ⟨4765700,4983018⟩,
  ⟨4765277,4982612⟩,
  ⟨4764854,4982206⟩,
  ⟨4764431,4981800⟩,
  ⟨4764009,4981395⟩,
  ⟨4763588,4980990⟩,
  ⟨4763166,4980585⟩,
  ⟨4762745,4980181⟩,
  ⟨4762325,4979777⟩
]

theorem screenA482200Block00928_00960 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00928 screenA482200Boundary00960 screenA482200Rows00928_00960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 928 screenA482200Rows00928_00960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows00960_00992 : List CellEndpoint := [
  ⟨4761905,4979374⟩,
  ⟨4761485,4978970⟩,
  ⟨4761066,4978568⟩,
  ⟨4760647,4978166⟩,
  ⟨4760229,4977764⟩,
  ⟨4759810,4977362⟩,
  ⟨4759393,4976961⟩,
  ⟨4758976,4976560⟩,
  ⟨4758559,4976160⟩,
  ⟨4758142,4975760⟩,
  ⟨4757726,4975361⟩,
  ⟨4757310,4974961⟩,
  ⟨4756895,4974563⟩,
  ⟨4756480,4974164⟩,
  ⟨4756066,4973766⟩,
  ⟨4755651,4973368⟩,
  ⟨4755238,4972971⟩,
  ⟨4754824,4972574⟩,
  ⟨4754411,4972178⟩,
  ⟨4753999,4971781⟩,
  ⟨4753587,4971386⟩,
  ⟨4753175,4970990⟩,
  ⟨4752763,4970595⟩,
  ⟨4752352,4970201⟩,
  ⟨4751942,4969806⟩,
  ⟨4751532,4969412⟩,
  ⟨4751122,4969019⟩,
  ⟨4750712,4968626⟩,
  ⟨4750303,4968233⟩,
  ⟨4749894,4967840⟩,
  ⟨4749486,4967448⟩,
  ⟨4749078,4967057⟩
]

theorem screenA482200Block00960_00992 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00960 screenA482200Boundary00992 screenA482200Rows00960_00992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 960 screenA482200Rows00960_00992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows00992_01024 : List CellEndpoint := [
  ⟨4748670,4966665⟩,
  ⟨4748263,4966274⟩,
  ⟨4747856,4965884⟩,
  ⟨4747450,4965493⟩,
  ⟨4747044,4965104⟩,
  ⟨4746638,4964714⟩,
  ⟨4746233,4964325⟩,
  ⟨4745828,4963936⟩,
  ⟨4745423,4963548⟩,
  ⟨4745019,4963160⟩,
  ⟨4744615,4962772⟩,
  ⟨4744212,4962385⟩,
  ⟨4743809,4961998⟩,
  ⟨4743406,4961611⟩,
  ⟨4743003,4961225⟩,
  ⟨4742601,4960839⟩,
  ⟨4742200,4960453⟩,
  ⟨4741799,4960068⟩,
  ⟨4741398,4959683⟩,
  ⟨4740997,4959298⟩,
  ⟨4740597,4958914⟩,
  ⟨4740197,4958530⟩,
  ⟨4739798,4958147⟩,
  ⟨4739399,4957764⟩,
  ⟨4739000,4957381⟩,
  ⟨4738602,4956999⟩,
  ⟨4738204,4956617⟩,
  ⟨4737806,4956235⟩,
  ⟨4737409,4955854⟩,
  ⟨4737012,4955473⟩,
  ⟨4736615,4955092⟩,
  ⟨4736219,4954712⟩
]

theorem screenA482200Block00992_01024 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00992 screenA482200Boundary01024 screenA482200Rows00992_01024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 992 screenA482200Rows00992_01024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows00512_00576 : List CellEndpoint := screenA482200Rows00512_00544++screenA482200Rows00544_00576
theorem screenA482200Block00512_00576 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00512 screenA482200Boundary00576 screenA482200Rows00512_00576 :=
  screenA482200Block00512_00544.append screenA482200Block00544_00576

def screenA482200Rows00576_00640 : List CellEndpoint := screenA482200Rows00576_00608++screenA482200Rows00608_00640
theorem screenA482200Block00576_00640 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00576 screenA482200Boundary00640 screenA482200Rows00576_00640 :=
  screenA482200Block00576_00608.append screenA482200Block00608_00640

def screenA482200Rows00512_00640 : List CellEndpoint := screenA482200Rows00512_00576++screenA482200Rows00576_00640
theorem screenA482200Block00512_00640 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00512 screenA482200Boundary00640 screenA482200Rows00512_00640 :=
  screenA482200Block00512_00576.append screenA482200Block00576_00640

def screenA482200Rows00640_00704 : List CellEndpoint := screenA482200Rows00640_00672++screenA482200Rows00672_00704
theorem screenA482200Block00640_00704 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00640 screenA482200Boundary00704 screenA482200Rows00640_00704 :=
  screenA482200Block00640_00672.append screenA482200Block00672_00704

def screenA482200Rows00704_00768 : List CellEndpoint := screenA482200Rows00704_00736++screenA482200Rows00736_00768
theorem screenA482200Block00704_00768 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00704 screenA482200Boundary00768 screenA482200Rows00704_00768 :=
  screenA482200Block00704_00736.append screenA482200Block00736_00768

def screenA482200Rows00640_00768 : List CellEndpoint := screenA482200Rows00640_00704++screenA482200Rows00704_00768
theorem screenA482200Block00640_00768 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00640 screenA482200Boundary00768 screenA482200Rows00640_00768 :=
  screenA482200Block00640_00704.append screenA482200Block00704_00768

def screenA482200Rows00512_00768 : List CellEndpoint := screenA482200Rows00512_00640++screenA482200Rows00640_00768
theorem screenA482200Block00512_00768 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00512 screenA482200Boundary00768 screenA482200Rows00512_00768 :=
  screenA482200Block00512_00640.append screenA482200Block00640_00768

def screenA482200Rows00768_00832 : List CellEndpoint := screenA482200Rows00768_00800++screenA482200Rows00800_00832
theorem screenA482200Block00768_00832 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00768 screenA482200Boundary00832 screenA482200Rows00768_00832 :=
  screenA482200Block00768_00800.append screenA482200Block00800_00832

def screenA482200Rows00832_00896 : List CellEndpoint := screenA482200Rows00832_00864++screenA482200Rows00864_00896
theorem screenA482200Block00832_00896 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00832 screenA482200Boundary00896 screenA482200Rows00832_00896 :=
  screenA482200Block00832_00864.append screenA482200Block00864_00896

def screenA482200Rows00768_00896 : List CellEndpoint := screenA482200Rows00768_00832++screenA482200Rows00832_00896
theorem screenA482200Block00768_00896 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00768 screenA482200Boundary00896 screenA482200Rows00768_00896 :=
  screenA482200Block00768_00832.append screenA482200Block00832_00896

def screenA482200Rows00896_00960 : List CellEndpoint := screenA482200Rows00896_00928++screenA482200Rows00928_00960
theorem screenA482200Block00896_00960 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00896 screenA482200Boundary00960 screenA482200Rows00896_00960 :=
  screenA482200Block00896_00928.append screenA482200Block00928_00960

def screenA482200Rows00960_01024 : List CellEndpoint := screenA482200Rows00960_00992++screenA482200Rows00992_01024
theorem screenA482200Block00960_01024 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00960 screenA482200Boundary01024 screenA482200Rows00960_01024 :=
  screenA482200Block00960_00992.append screenA482200Block00992_01024

def screenA482200Rows00896_01024 : List CellEndpoint := screenA482200Rows00896_00960++screenA482200Rows00960_01024
theorem screenA482200Block00896_01024 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00896 screenA482200Boundary01024 screenA482200Rows00896_01024 :=
  screenA482200Block00896_00960.append screenA482200Block00960_01024

def screenA482200Rows00768_01024 : List CellEndpoint := screenA482200Rows00768_00896++screenA482200Rows00896_01024
theorem screenA482200Block00768_01024 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00768 screenA482200Boundary01024 screenA482200Rows00768_01024 :=
  screenA482200Block00768_00896.append screenA482200Block00896_01024

def screenA482200Rows00512_01024 : List CellEndpoint := screenA482200Rows00512_00768++screenA482200Rows00768_01024
theorem screenA482200Block00512_01024 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00512 screenA482200Boundary01024 screenA482200Rows00512_01024 :=
  screenA482200Block00512_00768.append screenA482200Block00768_01024

end V8.RealModel.ScreenGrid
