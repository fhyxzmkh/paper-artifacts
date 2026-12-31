import V8Math.ScreenA433200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA433200Rows00512_00544 : List CellEndpoint := [
  ⟨4988360,5197317⟩,
  ⟨4987607,5196591⟩,
  ⟨4986856,5195867⟩,
  ⟨4986106,5195144⟩,
  ⟨4985358,5194422⟩,
  ⟨4984610,5193702⟩,
  ⟨4983864,5192982⟩,
  ⟨4983120,5192265⟩,
  ⟨4982377,5191548⟩,
  ⟨4981635,5190833⟩,
  ⟨4980894,5190119⟩,
  ⟨4980155,5189406⟩,
  ⟨4979417,5188694⟩,
  ⟨4978680,5187984⟩,
  ⟨4977945,5187275⟩,
  ⟨4977211,5186567⟩,
  ⟨4976478,5185861⟩,
  ⟨4975746,5185156⟩,
  ⟨4975016,5184452⟩,
  ⟨4974287,5183749⟩,
  ⟨4973559,5183047⟩,
  ⟨4972833,5182347⟩,
  ⟨4972108,5181648⟩,
  ⟨4971384,5180950⟩,
  ⟨4970661,5180254⟩,
  ⟨4969940,5179558⟩,
  ⟨4969220,5178864⟩,
  ⟨4968501,5178171⟩,
  ⟨4967783,5177479⟩,
  ⟨4967066,5176789⟩,
  ⟨4966351,5176099⟩,
  ⟨4965637,5175411⟩
]

theorem screenA433200Block00512_00544 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00512 screenA433200Boundary00544 screenA433200Rows00512_00544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 512 screenA433200Rows00512_00544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows00544_00576 : List CellEndpoint := [
  ⟨4964924,5174724⟩,
  ⟨4964213,5174038⟩,
  ⟨4963502,5173353⟩,
  ⟨4962793,5172670⟩,
  ⟨4962085,5171987⟩,
  ⟨4961378,5171306⟩,
  ⟨4960673,5170626⟩,
  ⟨4959968,5169947⟩,
  ⟨4959265,5169270⟩,
  ⟨4958563,5168593⟩,
  ⟨4957862,5167917⟩,
  ⟨4957162,5167243⟩,
  ⟨4956464,5166570⟩,
  ⟨4955766,5165898⟩,
  ⟨4955070,5165227⟩,
  ⟨4954375,5164557⟩,
  ⟨4953681,5163888⟩,
  ⟨4952988,5163221⟩,
  ⟨4952297,5162554⟩,
  ⟨4951606,5161889⟩,
  ⟨4950917,5161225⟩,
  ⟨4950229,5160561⟩,
  ⟨4949541,5159899⟩,
  ⟨4948855,5159238⟩,
  ⟨4948171,5158578⟩,
  ⟨4947487,5157920⟩,
  ⟨4946804,5157262⟩,
  ⟨4946123,5156605⟩,
  ⟨4945442,5155949⟩,
  ⟨4944763,5155295⟩,
  ⟨4944085,5154641⟩,
  ⟨4943407,5153989⟩
]

theorem screenA433200Block00544_00576 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00544 screenA433200Boundary00576 screenA433200Rows00544_00576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 544 screenA433200Rows00544_00576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows00576_00608 : List CellEndpoint := [
  ⟨4942731,5153338⟩,
  ⟨4942056,5152687⟩,
  ⟨4941382,5152038⟩,
  ⟨4940710,5151390⟩,
  ⟨4940038,5150743⟩,
  ⟨4939367,5150096⟩,
  ⟨4938698,5149451⟩,
  ⟨4938029,5148807⟩,
  ⟨4937362,5148164⟩,
  ⟨4936695,5147522⟩,
  ⟨4936030,5146881⟩,
  ⟨4935365,5146241⟩,
  ⟨4934702,5145602⟩,
  ⟨4934040,5144964⟩,
  ⟨4933379,5144327⟩,
  ⟨4932719,5143691⟩,
  ⟨4932059,5143056⟩,
  ⟨4931401,5142423⟩,
  ⟨4930744,5141790⟩,
  ⟨4930088,5141158⟩,
  ⟨4929433,5140527⟩,
  ⟨4928779,5139897⟩,
  ⟨4928126,5139268⟩,
  ⟨4927474,5138640⟩,
  ⟨4926823,5138013⟩,
  ⟨4926173,5137387⟩,
  ⟨4925524,5136761⟩,
  ⟨4924876,5136137⟩,
  ⟨4924229,5135514⟩,
  ⟨4923583,5134892⟩,
  ⟨4922938,5134271⟩,
  ⟨4922294,5133650⟩
]

theorem screenA433200Block00576_00608 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00576 screenA433200Boundary00608 screenA433200Rows00576_00608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 576 screenA433200Rows00576_00608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows00608_00640 : List CellEndpoint := [
  ⟨4921651,5133031⟩,
  ⟨4921009,5132413⟩,
  ⟨4920368,5131795⟩,
  ⟨4919728,5131179⟩,
  ⟨4919088,5130563⟩,
  ⟨4918450,5129949⟩,
  ⟨4917813,5129335⟩,
  ⟨4917177,5128722⟩,
  ⟨4916541,5128110⟩,
  ⟨4915907,5127499⟩,
  ⟨4915273,5126889⟩,
  ⟨4914641,5126280⟩,
  ⟨4914009,5125672⟩,
  ⟨4913379,5125065⟩,
  ⟨4912749,5124458⟩,
  ⟨4912120,5123853⟩,
  ⟨4911493,5123248⟩,
  ⟨4910866,5122645⟩,
  ⟨4910240,5122042⟩,
  ⟨4909615,5121440⟩,
  ⟨4908991,5120839⟩,
  ⟨4908367,5120239⟩,
  ⟨4907745,5119640⟩,
  ⟨4907124,5119042⟩,
  ⟨4906503,5118444⟩,
  ⟨4905884,5117848⟩,
  ⟨4905265,5117252⟩,
  ⟨4904647,5116658⟩,
  ⟨4904031,5116064⟩,
  ⟨4903415,5115471⟩,
  ⟨4902800,5114878⟩,
  ⟨4902185,5114287⟩
]

theorem screenA433200Block00608_00640 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00608 screenA433200Boundary00640 screenA433200Rows00608_00640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 608 screenA433200Rows00608_00640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows00640_00672 : List CellEndpoint := [
  ⟨4901572,5113697⟩,
  ⟨4900960,5113107⟩,
  ⟨4900348,5112518⟩,
  ⟨4899738,5111931⟩,
  ⟨4899128,5111344⟩,
  ⟨4898519,5110757⟩,
  ⟨4897911,5110172⟩,
  ⟨4897304,5109588⟩,
  ⟨4896698,5109004⟩,
  ⟨4896092,5108421⟩,
  ⟨4895488,5107839⟩,
  ⟨4894884,5107258⟩,
  ⟨4894281,5106678⟩,
  ⟨4893679,5106098⟩,
  ⟨4893078,5105520⟩,
  ⟨4892478,5104942⟩,
  ⟨4891878,5104365⟩,
  ⟨4891280,5103789⟩,
  ⟨4890682,5103213⟩,
  ⟨4890085,5102639⟩,
  ⟨4889489,5102065⟩,
  ⟨4888894,5101492⟩,
  ⟨4888299,5100920⟩,
  ⟨4887706,5100348⟩,
  ⟨4887113,5099778⟩,
  ⟨4886521,5099208⟩,
  ⟨4885930,5098639⟩,
  ⟨4885340,5098071⟩,
  ⟨4884750,5097504⟩,
  ⟨4884162,5096937⟩,
  ⟨4883574,5096371⟩,
  ⟨4882987,5095806⟩
]

theorem screenA433200Block00640_00672 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00640 screenA433200Boundary00672 screenA433200Rows00640_00672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 640 screenA433200Rows00640_00672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows00672_00704 : List CellEndpoint := [
  ⟨4882401,5095242⟩,
  ⟨4881815,5094679⟩,
  ⟨4881231,5094116⟩,
  ⟨4880647,5093554⟩,
  ⟨4880064,5092993⟩,
  ⟨4879482,5092433⟩,
  ⟨4878900,5091873⟩,
  ⟨4878319,5091315⟩,
  ⟨4877740,5090756⟩,
  ⟨4877161,5090199⟩,
  ⟨4876582,5089643⟩,
  ⟨4876005,5089087⟩,
  ⟨4875428,5088532⟩,
  ⟨4874852,5087978⟩,
  ⟨4874277,5087424⟩,
  ⟨4873703,5086872⟩,
  ⟨4873129,5086320⟩,
  ⟨4872556,5085768⟩,
  ⟨4871984,5085218⟩,
  ⟨4871413,5084668⟩,
  ⟨4870842,5084119⟩,
  ⟨4870272,5083571⟩,
  ⟨4869703,5083023⟩,
  ⟨4869135,5082477⟩,
  ⟨4868568,5081930⟩,
  ⟨4868001,5081385⟩,
  ⟨4867435,5080841⟩,
  ⟨4866870,5080297⟩,
  ⟨4866305,5079753⟩,
  ⟨4865741,5079211⟩,
  ⟨4865178,5078669⟩,
  ⟨4864616,5078128⟩
]

theorem screenA433200Block00672_00704 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00672 screenA433200Boundary00704 screenA433200Rows00672_00704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 672 screenA433200Rows00672_00704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows00704_00736 : List CellEndpoint := [
  ⟨4864054,5077588⟩,
  ⟨4863493,5077048⟩,
  ⟨4862933,5076510⟩,
  ⟨4862374,5075971⟩,
  ⟨4861815,5075434⟩,
  ⟨4861258,5074897⟩,
  ⟨4860700,5074361⟩,
  ⟨4860144,5073826⟩,
  ⟨4859588,5073291⟩,
  ⟨4859033,5072757⟩,
  ⟨4858479,5072224⟩,
  ⟨4857925,5071691⟩,
  ⟨4857372,5071160⟩,
  ⟨4856820,5070628⟩,
  ⟨4856269,5070098⟩,
  ⟨4855718,5069568⟩,
  ⟨4855168,5069039⟩,
  ⟨4854619,5068511⟩,
  ⟨4854070,5067983⟩,
  ⟨4853522,5067456⟩,
  ⟨4852975,5066929⟩,
  ⟨4852429,5066404⟩,
  ⟨4851883,5065879⟩,
  ⟨4851338,5065354⟩,
  ⟨4850793,5064831⟩,
  ⟨4850249,5064308⟩,
  ⟨4849706,5063785⟩,
  ⟨4849164,5063263⟩,
  ⟨4848622,5062742⟩,
  ⟨4848081,5062222⟩,
  ⟨4847541,5061702⟩,
  ⟨4847001,5061183⟩
]

theorem screenA433200Block00704_00736 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00704 screenA433200Boundary00736 screenA433200Rows00704_00736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 704 screenA433200Rows00704_00736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows00736_00768 : List CellEndpoint := [
  ⟨4846462,5060665⟩,
  ⟨4845924,5060147⟩,
  ⟨4845386,5059630⟩,
  ⟨4844849,5059114⟩,
  ⟨4844313,5058598⟩,
  ⟨4843778,5058083⟩,
  ⟨4843243,5057568⟩,
  ⟨4842708,5057054⟩,
  ⟨4842175,5056541⟩,
  ⟨4841642,5056029⟩,
  ⟨4841109,5055517⟩,
  ⟨4840578,5055005⟩,
  ⟨4840047,5054495⟩,
  ⟨4839516,5053985⟩,
  ⟨4838987,5053475⟩,
  ⟨4838458,5052967⟩,
  ⟨4837929,5052458⟩,
  ⟨4837402,5051951⟩,
  ⟨4836875,5051444⟩,
  ⟨4836348,5050938⟩,
  ⟨4835822,5050432⟩,
  ⟨4835297,5049927⟩,
  ⟨4834773,5049423⟩,
  ⟨4834249,5048919⟩,
  ⟨4833726,5048416⟩,
  ⟨4833203,5047913⟩,
  ⟨4832681,5047411⟩,
  ⟨4832160,5046910⟩,
  ⟨4831639,5046409⟩,
  ⟨4831119,5045909⟩,
  ⟨4830599,5045410⟩,
  ⟨4830081,5044911⟩
]

theorem screenA433200Block00736_00768 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00736 screenA433200Boundary00768 screenA433200Rows00736_00768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 736 screenA433200Rows00736_00768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows00768_00800 : List CellEndpoint := [
  ⟨4829562,5044413⟩,
  ⟨4829045,5043915⟩,
  ⟨4828528,5043418⟩,
  ⟨4828011,5042921⟩,
  ⟨4827496,5042425⟩,
  ⟨4826981,5041930⟩,
  ⟨4826466,5041435⟩,
  ⟨4825952,5040941⟩,
  ⟨4825439,5040448⟩,
  ⟨4824926,5039955⟩,
  ⟨4824414,5039463⟩,
  ⟨4823903,5038971⟩,
  ⟨4823392,5038480⟩,
  ⟨4822882,5037989⟩,
  ⟨4822372,5037499⟩,
  ⟨4821863,5037010⟩,
  ⟨4821355,5036521⟩,
  ⟨4820847,5036033⟩,
  ⟨4820339,5035545⟩,
  ⟨4819833,5035058⟩,
  ⟨4819327,5034571⟩,
  ⟨4818821,5034086⟩,
  ⟨4818316,5033600⟩,
  ⟨4817812,5033115⟩,
  ⟨4817308,5032631⟩,
  ⟨4816805,5032147⟩,
  ⟨4816303,5031664⟩,
  ⟨4815801,5031182⟩,
  ⟨4815299,5030700⟩,
  ⟨4814799,5030218⟩,
  ⟨4814298,5029738⟩,
  ⟨4813799,5029257⟩
]

theorem screenA433200Block00768_00800 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00768 screenA433200Boundary00800 screenA433200Rows00768_00800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 768 screenA433200Rows00768_00800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows00800_00832 : List CellEndpoint := [
  ⟨4813300,5028778⟩,
  ⟨4812801,5028298⟩,
  ⟨4812303,5027820⟩,
  ⟨4811806,5027342⟩,
  ⟨4811309,5026864⟩,
  ⟨4810813,5026387⟩,
  ⟨4810317,5025911⟩,
  ⟨4809822,5025435⟩,
  ⟨4809328,5024960⟩,
  ⟨4808834,5024485⟩,
  ⟨4808341,5024011⟩,
  ⟨4807848,5023537⟩,
  ⟨4807356,5023064⟩,
  ⟨4806864,5022591⟩,
  ⟨4806373,5022119⟩,
  ⟨4805882,5021648⟩,
  ⟨4805392,5021177⟩,
  ⟨4804903,5020706⟩,
  ⟨4804414,5020236⟩,
  ⟨4803925,5019767⟩,
  ⟨4803438,5019298⟩,
  ⟨4802950,5018830⟩,
  ⟨4802464,5018362⟩,
  ⟨4801977,5017895⟩,
  ⟨4801492,5017428⟩,
  ⟨4801007,5016962⟩,
  ⟨4800522,5016496⟩,
  ⟨4800038,5016031⟩,
  ⟨4799555,5015567⟩,
  ⟨4799072,5015102⟩,
  ⟨4798589,5014639⟩,
  ⟨4798107,5014176⟩
]

theorem screenA433200Block00800_00832 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00800 screenA433200Boundary00832 screenA433200Rows00800_00832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 800 screenA433200Rows00800_00832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows00832_00864 : List CellEndpoint := [
  ⟨4797626,5013713⟩,
  ⟨4797145,5013251⟩,
  ⟨4796665,5012790⟩,
  ⟨4796185,5012329⟩,
  ⟨4795706,5011868⟩,
  ⟨4795227,5011408⟩,
  ⟨4794749,5010949⟩,
  ⟨4794272,5010490⟩,
  ⟨4793795,5010031⟩,
  ⟨4793318,5009573⟩,
  ⟨4792842,5009116⟩,
  ⟨4792366,5008659⟩,
  ⟨4791891,5008202⟩,
  ⟨4791417,5007746⟩,
  ⟨4790943,5007291⟩,
  ⟨4790469,5006836⟩,
  ⟨4789996,5006382⟩,
  ⟨4789524,5005928⟩,
  ⟨4789052,5005474⟩,
  ⟨4788581,5005021⟩,
  ⟨4788110,5004569⟩,
  ⟨4787639,5004117⟩,
  ⟨4787170,5003665⟩,
  ⟨4786700,5003214⟩,
  ⟨4786231,5002764⟩,
  ⟨4785763,5002314⟩,
  ⟨4785295,5001864⟩,
  ⟨4784828,5001415⟩,
  ⟨4784361,5000967⟩,
  ⟨4783894,5000519⟩,
  ⟨4783429,5000071⟩,
  ⟨4782963,4999624⟩
]

theorem screenA433200Block00832_00864 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00832 screenA433200Boundary00864 screenA433200Rows00832_00864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 832 screenA433200Rows00832_00864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows00864_00896 : List CellEndpoint := [
  ⟨4782498,4999177⟩,
  ⟨4782034,4998731⟩,
  ⟨4781570,4998286⟩,
  ⟨4781107,4997840⟩,
  ⟨4780644,4997396⟩,
  ⟨4780181,4996951⟩,
  ⟨4779719,4996508⟩,
  ⟨4779258,4996064⟩,
  ⟨4778797,4995622⟩,
  ⟨4778337,4995179⟩,
  ⟨4777877,4994737⟩,
  ⟨4777417,4994296⟩,
  ⟨4776958,4993855⟩,
  ⟨4776500,4993415⟩,
  ⟨4776042,4992975⟩,
  ⟨4775584,4992535⟩,
  ⟨4775127,4992096⟩,
  ⟨4774670,4991657⟩,
  ⟨4774214,4991219⟩,
  ⟨4773759,4990781⟩,
  ⟨4773303,4990344⟩,
  ⟨4772849,4989907⟩,
  ⟨4772395,4989471⟩,
  ⟨4771941,4989035⟩,
  ⟨4771488,4988600⟩,
  ⟨4771035,4988165⟩,
  ⟨4770582,4987730⟩,
  ⟨4770131,4987296⟩,
  ⟨4769679,4986863⟩,
  ⟨4769228,4986430⟩,
  ⟨4768778,4985997⟩,
  ⟨4768328,4985565⟩
]

theorem screenA433200Block00864_00896 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00864 screenA433200Boundary00896 screenA433200Rows00864_00896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 864 screenA433200Rows00864_00896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows00896_00928 : List CellEndpoint := [
  ⟨4767878,4985133⟩,
  ⟨4767429,4984702⟩,
  ⟨4766980,4984271⟩,
  ⟨4766532,4983840⟩,
  ⟨4766085,4983410⟩,
  ⟨4765637,4982981⟩,
  ⟨4765190,4982551⟩,
  ⟨4764744,4982123⟩,
  ⟨4764298,4981695⟩,
  ⟨4763853,4981267⟩,
  ⟨4763408,4980839⟩,
  ⟨4762963,4980412⟩,
  ⟨4762519,4979986⟩,
  ⟨4762076,4979560⟩,
  ⟨4761632,4979134⟩,
  ⟨4761190,4978709⟩,
  ⟨4760747,4978284⟩,
  ⟨4760306,4977860⟩,
  ⟨4759864,4977436⟩,
  ⟨4759423,4977013⟩,
  ⟨4758983,4976590⟩,
  ⟨4758543,4976167⟩,
  ⟨4758103,4975745⟩,
  ⟨4757664,4975323⟩,
  ⟨4757225,4974902⟩,
  ⟨4756787,4974481⟩,
  ⟨4756349,4974060⟩,
  ⟨4755912,4973640⟩,
  ⟨4755475,4973221⟩,
  ⟨4755038,4972801⟩,
  ⟨4754602,4972383⟩,
  ⟨4754166,4971964⟩
]

theorem screenA433200Block00896_00928 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00896 screenA433200Boundary00928 screenA433200Rows00896_00928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 896 screenA433200Rows00896_00928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows00928_00960 : List CellEndpoint := [
  ⟨4753731,4971546⟩,
  ⟨4753296,4971129⟩,
  ⟨4752862,4970712⟩,
  ⟨4752428,4970295⟩,
  ⟨4751994,4969879⟩,
  ⟨4751561,4969463⟩,
  ⟨4751128,4969047⟩,
  ⟨4750696,4968632⟩,
  ⟨4750264,4968217⟩,
  ⟨4749833,4967803⟩,
  ⟨4749402,4967389⟩,
  ⟨4748971,4966976⟩,
  ⟨4748541,4966563⟩,
  ⟨4748112,4966150⟩,
  ⟨4747682,4965738⟩,
  ⟨4747253,4965326⟩,
  ⟨4746825,4964915⟩,
  ⟨4746397,4964504⟩,
  ⟨4745969,4964093⟩,
  ⟨4745542,4963683⟩,
  ⟨4745115,4963274⟩,
  ⟨4744689,4962864⟩,
  ⟨4744263,4962455⟩,
  ⟨4743837,4962047⟩,
  ⟨4743412,4961638⟩,
  ⟨4742987,4961231⟩,
  ⟨4742563,4960823⟩,
  ⟨4742139,4960416⟩,
  ⟨4741716,4960010⟩,
  ⟨4741293,4959603⟩,
  ⟨4740870,4959198⟩,
  ⟨4740448,4958792⟩
]

theorem screenA433200Block00928_00960 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00928 screenA433200Boundary00960 screenA433200Rows00928_00960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 928 screenA433200Rows00928_00960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows00960_00992 : List CellEndpoint := [
  ⟨4740026,4958387⟩,
  ⟨4739604,4957983⟩,
  ⟨4739183,4957578⟩,
  ⟨4738763,4957175⟩,
  ⟨4738342,4956771⟩,
  ⟨4737922,4956368⟩,
  ⟨4737503,4955965⟩,
  ⟨4737084,4955563⟩,
  ⟨4736665,4955161⟩,
  ⟨4736247,4954760⟩,
  ⟨4735829,4954358⟩,
  ⟨4735412,4953958⟩,
  ⟨4734994,4953557⟩,
  ⟨4734578,4953157⟩,
  ⟨4734161,4952758⟩,
  ⟨4733746,4952358⟩,
  ⟨4733330,4951960⟩,
  ⟨4732915,4951561⟩,
  ⟨4732500,4951163⟩,
  ⟨4732086,4950765⟩,
  ⟨4731672,4950368⟩,
  ⟨4731258,4949971⟩,
  ⟨4730845,4949574⟩,
  ⟨4730432,4949178⟩,
  ⟨4730020,4948782⟩,
  ⟨4729608,4948387⟩,
  ⟨4729196,4947992⟩,
  ⟨4728785,4947597⟩,
  ⟨4728374,4947203⟩,
  ⟨4727964,4946809⟩,
  ⟨4727554,4946415⟩,
  ⟨4727144,4946022⟩
]

theorem screenA433200Block00960_00992 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00960 screenA433200Boundary00992 screenA433200Rows00960_00992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 960 screenA433200Rows00960_00992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows00992_01024 : List CellEndpoint := [
  ⟨4726735,4945629⟩,
  ⟨4726326,4945236⟩,
  ⟨4725917,4944844⟩,
  ⟨4725509,4944452⟩,
  ⟨4725101,4944061⟩,
  ⟨4724693,4943670⟩,
  ⟨4724286,4943279⟩,
  ⟨4723880,4942889⟩,
  ⟨4723473,4942499⟩,
  ⟨4723067,4942109⟩,
  ⟨4722662,4941720⟩,
  ⟨4722257,4941331⟩,
  ⟨4721852,4940943⟩,
  ⟨4721447,4940554⟩,
  ⟨4721043,4940167⟩,
  ⟨4720639,4939779⟩,
  ⟨4720236,4939392⟩,
  ⟨4719833,4939005⟩,
  ⟨4719430,4938619⟩,
  ⟨4719028,4938233⟩,
  ⟨4718626,4937847⟩,
  ⟨4718225,4937462⟩,
  ⟨4717824,4937077⟩,
  ⟨4717423,4936692⟩,
  ⟨4717022,4936308⟩,
  ⟨4716622,4935924⟩,
  ⟨4716223,4935540⟩,
  ⟨4715823,4935157⟩,
  ⟨4715424,4934774⟩,
  ⟨4715026,4934392⟩,
  ⟨4714627,4934010⟩,
  ⟨4714229,4933628⟩
]

theorem screenA433200Block00992_01024 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00992 screenA433200Boundary01024 screenA433200Rows00992_01024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 992 screenA433200Rows00992_01024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows00512_00576 : List CellEndpoint := screenA433200Rows00512_00544++screenA433200Rows00544_00576
theorem screenA433200Block00512_00576 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00512 screenA433200Boundary00576 screenA433200Rows00512_00576 :=
  screenA433200Block00512_00544.append screenA433200Block00544_00576

def screenA433200Rows00576_00640 : List CellEndpoint := screenA433200Rows00576_00608++screenA433200Rows00608_00640
theorem screenA433200Block00576_00640 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00576 screenA433200Boundary00640 screenA433200Rows00576_00640 :=
  screenA433200Block00576_00608.append screenA433200Block00608_00640

def screenA433200Rows00512_00640 : List CellEndpoint := screenA433200Rows00512_00576++screenA433200Rows00576_00640
theorem screenA433200Block00512_00640 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00512 screenA433200Boundary00640 screenA433200Rows00512_00640 :=
  screenA433200Block00512_00576.append screenA433200Block00576_00640

def screenA433200Rows00640_00704 : List CellEndpoint := screenA433200Rows00640_00672++screenA433200Rows00672_00704
theorem screenA433200Block00640_00704 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00640 screenA433200Boundary00704 screenA433200Rows00640_00704 :=
  screenA433200Block00640_00672.append screenA433200Block00672_00704

def screenA433200Rows00704_00768 : List CellEndpoint := screenA433200Rows00704_00736++screenA433200Rows00736_00768
theorem screenA433200Block00704_00768 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00704 screenA433200Boundary00768 screenA433200Rows00704_00768 :=
  screenA433200Block00704_00736.append screenA433200Block00736_00768

def screenA433200Rows00640_00768 : List CellEndpoint := screenA433200Rows00640_00704++screenA433200Rows00704_00768
theorem screenA433200Block00640_00768 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00640 screenA433200Boundary00768 screenA433200Rows00640_00768 :=
  screenA433200Block00640_00704.append screenA433200Block00704_00768

def screenA433200Rows00512_00768 : List CellEndpoint := screenA433200Rows00512_00640++screenA433200Rows00640_00768
theorem screenA433200Block00512_00768 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00512 screenA433200Boundary00768 screenA433200Rows00512_00768 :=
  screenA433200Block00512_00640.append screenA433200Block00640_00768

def screenA433200Rows00768_00832 : List CellEndpoint := screenA433200Rows00768_00800++screenA433200Rows00800_00832
theorem screenA433200Block00768_00832 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00768 screenA433200Boundary00832 screenA433200Rows00768_00832 :=
  screenA433200Block00768_00800.append screenA433200Block00800_00832

def screenA433200Rows00832_00896 : List CellEndpoint := screenA433200Rows00832_00864++screenA433200Rows00864_00896
theorem screenA433200Block00832_00896 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00832 screenA433200Boundary00896 screenA433200Rows00832_00896 :=
  screenA433200Block00832_00864.append screenA433200Block00864_00896

def screenA433200Rows00768_00896 : List CellEndpoint := screenA433200Rows00768_00832++screenA433200Rows00832_00896
theorem screenA433200Block00768_00896 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00768 screenA433200Boundary00896 screenA433200Rows00768_00896 :=
  screenA433200Block00768_00832.append screenA433200Block00832_00896

def screenA433200Rows00896_00960 : List CellEndpoint := screenA433200Rows00896_00928++screenA433200Rows00928_00960
theorem screenA433200Block00896_00960 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00896 screenA433200Boundary00960 screenA433200Rows00896_00960 :=
  screenA433200Block00896_00928.append screenA433200Block00928_00960

def screenA433200Rows00960_01024 : List CellEndpoint := screenA433200Rows00960_00992++screenA433200Rows00992_01024
theorem screenA433200Block00960_01024 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00960 screenA433200Boundary01024 screenA433200Rows00960_01024 :=
  screenA433200Block00960_00992.append screenA433200Block00992_01024

def screenA433200Rows00896_01024 : List CellEndpoint := screenA433200Rows00896_00960++screenA433200Rows00960_01024
theorem screenA433200Block00896_01024 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00896 screenA433200Boundary01024 screenA433200Rows00896_01024 :=
  screenA433200Block00896_00960.append screenA433200Block00960_01024

def screenA433200Rows00768_01024 : List CellEndpoint := screenA433200Rows00768_00896++screenA433200Rows00896_01024
theorem screenA433200Block00768_01024 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00768 screenA433200Boundary01024 screenA433200Rows00768_01024 :=
  screenA433200Block00768_00896.append screenA433200Block00896_01024

def screenA433200Rows00512_01024 : List CellEndpoint := screenA433200Rows00512_00768++screenA433200Rows00768_01024
theorem screenA433200Block00512_01024 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00512 screenA433200Boundary01024 screenA433200Rows00512_01024 :=
  screenA433200Block00512_00768.append screenA433200Block00768_01024

end V8.RealModel.ScreenGrid
