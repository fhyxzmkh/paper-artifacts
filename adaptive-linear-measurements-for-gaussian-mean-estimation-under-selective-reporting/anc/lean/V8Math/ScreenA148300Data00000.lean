import V8Math.ScreenA148300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA148300Rows00000_00032 : List CellEndpoint := [
  ⟨6854287,8000000⟩,
  ⟨6653258,7009665⟩,
  ⟨6532914,6813042⟩,
  ⟨6446225,6695455⟩,
  ⟨6378208,6610809⟩,
  ⟨6322114,6544430⟩,
  ⟨6274315,6489712⟩,
  ⟨6232626,6443102⟩,
  ⟨6195631,6402463⟩,
  ⟨6162360,6366412⟩,
  ⟨6132113,6333997⟩,
  ⟨6104376,6304537⟩,
  ⟨6078753,6277526⟩,
  ⟨6054939,6252581⟩,
  ⟨6032688,6229400⟩,
  ⟨6011802,6207745⟩,
  ⟨5992120,6187422⟩,
  ⟨5973507,6168274⟩,
  ⟨5955849,6150169⟩,
  ⟨5939052,6132996⟩,
  ⟨5923032,6116661⟩,
  ⟨5907719,6101085⟩,
  ⟨5893051,6086199⟩,
  ⟨5878976,6071941⟩,
  ⟨5865445,6058261⟩,
  ⟨5852417,6045112⟩,
  ⟨5839854,6032452⟩,
  ⟨5827724,6020247⟩,
  ⟨5815997,6008463⟩,
  ⟨5804646,5997072⟩,
  ⟨5793648,5986048⟩,
  ⟨5782980,5975366⟩
]

theorem screenA148300Block00000_00032 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00000 screenA148300Boundary00032 screenA148300Rows00000_00032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 0 screenA148300Rows00000_00032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows00032_00064 : List CellEndpoint := [
  ⟨5772622,5965007⟩,
  ⟨5762557,5954950⟩,
  ⟨5752767,5945178⟩,
  ⟨5743238,5935674⟩,
  ⟨5733956,5926424⟩,
  ⟨5724908,5917415⟩,
  ⟨5716082,5908633⟩,
  ⟨5707467,5900068⟩,
  ⟨5699052,5891708⟩,
  ⟨5690829,5883543⟩,
  ⟨5682789,5875565⟩,
  ⟨5674923,5867765⟩,
  ⟨5667224,5860135⟩,
  ⟨5659685,5852667⟩,
  ⟨5652298,5845354⟩,
  ⟨5645059,5838190⟩,
  ⟨5637960,5831169⟩,
  ⟨5630996,5824285⟩,
  ⟨5624162,5817533⟩,
  ⟨5617453,5810907⟩,
  ⟨5610865,5804402⟩,
  ⟨5604393,5798015⟩,
  ⟨5598033,5791741⟩,
  ⟨5591780,5785576⟩,
  ⟨5585632,5779516⟩,
  ⟨5579584,5773557⟩,
  ⟨5573634,5767696⟩,
  ⟨5567778,5761929⟩,
  ⟨5562014,5756255⟩,
  ⟨5556337,5750669⟩,
  ⟨5550746,5745169⟩,
  ⟨5545238,5739751⟩
]

theorem screenA148300Block00032_00064 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00032 screenA148300Boundary00064 screenA148300Rows00032_00064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 32 screenA148300Rows00032_00064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows00064_00096 : List CellEndpoint := [
  ⟨5539810,5734415⟩,
  ⟨5534460,5729157⟩,
  ⟨5529185,5723974⟩,
  ⟨5523985,5718865⟩,
  ⟨5518855,5713828⟩,
  ⟨5513795,5708859⟩,
  ⟨5508803,5703959⟩,
  ⟨5503876,5699124⟩,
  ⟨5499013,5694353⟩,
  ⟨5494212,5689644⟩,
  ⟨5489472,5684995⟩,
  ⟨5484791,5680405⟩,
  ⟨5480167,5675873⟩,
  ⟨5475600,5671397⟩,
  ⟨5471087,5666975⟩,
  ⟨5466627,5662606⟩,
  ⟨5462219,5658289⟩,
  ⟨5457862,5654022⟩,
  ⟨5453555,5649805⟩,
  ⟨5449296,5645636⟩,
  ⟨5445085,5641514⟩,
  ⟨5440920,5637438⟩,
  ⟨5436800,5633407⟩,
  ⟨5432724,5629420⟩,
  ⟨5428691,5625476⟩,
  ⟨5424701,5621574⟩,
  ⟨5420752,5617713⟩,
  ⟨5416843,5613892⟩,
  ⟨5412975,5610111⟩,
  ⟨5409145,5606368⟩,
  ⟨5405353,5602663⟩,
  ⟨5401598,5598994⟩
]

theorem screenA148300Block00064_00096 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00064 screenA148300Boundary00096 screenA148300Rows00064_00096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 64 screenA148300Rows00064_00096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows00096_00128 : List CellEndpoint := [
  ⟨5397879,5595362⟩,
  ⟨5394197,5591766⟩,
  ⟨5390550,5588204⟩,
  ⟨5386936,5584676⟩,
  ⟨5383357,5581181⟩,
  ⟨5379811,5577720⟩,
  ⟨5376297,5574290⟩,
  ⟨5372815,5570892⟩,
  ⟨5369364,5567524⟩,
  ⟨5365944,5564187⟩,
  ⟨5362554,5560880⟩,
  ⟨5359193,5557602⟩,
  ⟨5355862,5554353⟩,
  ⟨5352559,5551132⟩,
  ⟨5349284,5547939⟩,
  ⟨5346036,5544772⟩,
  ⟨5342816,5541633⟩,
  ⟨5339622,5538520⟩,
  ⟨5336454,5535432⟩,
  ⟨5333312,5532370⟩,
  ⟨5330195,5529333⟩,
  ⟨5327103,5526320⟩,
  ⟨5324035,5523332⟩,
  ⟨5320992,5520367⟩,
  ⟨5317972,5517425⟩,
  ⟨5314975,5514507⟩,
  ⟨5312002,5511611⟩,
  ⟨5309050,5508737⟩,
  ⟨5306121,5505885⟩,
  ⟨5303214,5503055⟩,
  ⟨5300328,5500246⟩,
  ⟨5297464,5497457⟩
]

theorem screenA148300Block00096_00128 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00096 screenA148300Boundary00128 screenA148300Rows00096_00128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 96 screenA148300Rows00096_00128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows00128_00160 : List CellEndpoint := [
  ⟨5294620,5494690⟩,
  ⟨5291797,5491942⟩,
  ⟨5288994,5489215⟩,
  ⟨5286211,5486507⟩,
  ⟨5283448,5483818⟩,
  ⟨5280704,5481149⟩,
  ⟨5277979,5478498⟩,
  ⟨5275273,5475866⟩,
  ⟨5272586,5473252⟩,
  ⟨5269916,5470656⟩,
  ⟨5267265,5468077⟩,
  ⟨5264632,5465517⟩,
  ⟨5262016,5462973⟩,
  ⟨5259417,5460447⟩,
  ⟨5256835,5457937⟩,
  ⟨5254271,5455444⟩,
  ⟨5251722,5452967⟩,
  ⟨5249190,5450506⟩,
  ⟨5246675,5448061⟩,
  ⟨5244175,5445632⟩,
  ⟨5241691,5443218⟩,
  ⟨5239222,5440819⟩,
  ⟨5236769,5438436⟩,
  ⟨5234331,5436067⟩,
  ⟨5231908,5433713⟩,
  ⟨5229499,5431374⟩,
  ⟨5227106,5429049⟩,
  ⟨5224726,5426737⟩,
  ⟨5222361,5424440⟩,
  ⟨5220010,5422157⟩,
  ⟨5217672,5419887⟩,
  ⟨5215349,5417631⟩
]

theorem screenA148300Block00128_00160 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00128 screenA148300Boundary00160 screenA148300Rows00128_00160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 128 screenA148300Rows00128_00160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows00160_00192 : List CellEndpoint := [
  ⟨5213038,5415388⟩,
  ⟨5210741,5413158⟩,
  ⟨5208458,5410941⟩,
  ⟨5206187,5408737⟩,
  ⟨5203929,5406545⟩,
  ⟨5201684,5404366⟩,
  ⟨5199452,5402199⟩,
  ⟨5197232,5400045⟩,
  ⟨5195024,5397903⟩,
  ⟨5192829,5395772⟩,
  ⟨5190645,5393653⟩,
  ⟨5188474,5391546⟩,
  ⟨5186314,5389451⟩,
  ⟨5184165,5387366⟩,
  ⟨5182029,5385294⟩,
  ⟨5179903,5383232⟩,
  ⟨5177789,5381181⟩,
  ⟨5175686,5379141⟩,
  ⟨5173594,5377112⟩,
  ⟨5171513,5375094⟩,
  ⟨5169442,5373086⟩,
  ⟨5167382,5371088⟩,
  ⟨5165333,5369101⟩,
  ⟨5163294,5367124⟩,
  ⟨5161265,5365157⟩,
  ⟨5159247,5363200⟩,
  ⟨5157239,5361253⟩,
  ⟨5155240,5359316⟩,
  ⟨5153252,5357388⟩,
  ⟨5151273,5355470⟩,
  ⟨5149304,5353562⟩,
  ⟨5147345,5351663⟩
]

theorem screenA148300Block00160_00192 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00160 screenA148300Boundary00192 screenA148300Rows00160_00192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 160 screenA148300Rows00160_00192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows00192_00224 : List CellEndpoint := [
  ⟨5145395,5349773⟩,
  ⟨5143454,5347892⟩,
  ⟨5141523,5346021⟩,
  ⟨5139601,5344158⟩,
  ⟨5137688,5342305⟩,
  ⟨5135784,5340460⟩,
  ⟨5133889,5338624⟩,
  ⟨5132003,5336797⟩,
  ⟨5130126,5334978⟩,
  ⟨5128257,5333168⟩,
  ⟨5126397,5331366⟩,
  ⟨5124545,5329572⟩,
  ⟨5122702,5327787⟩,
  ⟨5120867,5326010⟩,
  ⟨5119041,5324241⟩,
  ⟨5117223,5322480⟩,
  ⟨5115412,5320727⟩,
  ⟨5113610,5318981⟩,
  ⟨5111816,5317244⟩,
  ⟨5110030,5315514⟩,
  ⟨5108251,5313792⟩,
  ⟨5106481,5312078⟩,
  ⟨5104718,5310371⟩,
  ⟨5102962,5308671⟩,
  ⟨5101215,5306979⟩,
  ⟨5099474,5305295⟩,
  ⟨5097741,5303617⟩,
  ⟨5096016,5301947⟩,
  ⟨5094297,5300283⟩,
  ⟨5092586,5298627⟩,
  ⟨5090882,5296978⟩,
  ⟨5089185,5295336⟩
]

theorem screenA148300Block00192_00224 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00192 screenA148300Boundary00224 screenA148300Rows00192_00224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 192 screenA148300Rows00192_00224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows00224_00256 : List CellEndpoint := [
  ⟨5087496,5293700⟩,
  ⟨5085813,5292072⟩,
  ⟨5084137,5290450⟩,
  ⟨5082468,5288835⟩,
  ⟨5080805,5287226⟩,
  ⟨5079150,5285625⟩,
  ⟨5077501,5284029⟩,
  ⟨5075859,5282440⟩,
  ⟨5074223,5280858⟩,
  ⟨5072594,5279282⟩,
  ⟨5070971,5277712⟩,
  ⟨5069355,5276148⟩,
  ⟨5067745,5274591⟩,
  ⟨5066141,5273040⟩,
  ⟨5064544,5271495⟩,
  ⟨5062953,5269956⟩,
  ⟨5061368,5268423⟩,
  ⟨5059789,5266896⟩,
  ⟨5058216,5265374⟩,
  ⟨5056649,5263859⟩,
  ⟨5055088,5262350⟩,
  ⟨5053533,5260846⟩,
  ⟨5051984,5259348⟩,
  ⟨5050441,5257856⟩,
  ⟨5048904,5256369⟩,
  ⟨5047372,5254888⟩,
  ⟨5045846,5253413⟩,
  ⟨5044325,5251942⟩,
  ⟨5042810,5250478⟩,
  ⟨5041301,5249019⟩,
  ⟨5039797,5247565⟩,
  ⟨5038299,5246117⟩
]

theorem screenA148300Block00224_00256 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00224 screenA148300Boundary00256 screenA148300Rows00224_00256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 224 screenA148300Rows00224_00256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows00256_00288 : List CellEndpoint := [
  ⟨5036806,5244673⟩,
  ⟨5035318,5243236⟩,
  ⟨5033836,5241803⟩,
  ⟨5032359,5240375⟩,
  ⟨5030888,5238953⟩,
  ⟨5029421,5237536⟩,
  ⟨5027960,5236124⟩,
  ⟨5026504,5234717⟩,
  ⟨5025053,5233314⟩,
  ⟨5023607,5231917⟩,
  ⟨5022166,5230525⟩,
  ⟨5020731,5229137⟩,
  ⟨5019300,5227755⟩,
  ⟨5017874,5226377⟩,
  ⟨5016453,5225004⟩,
  ⟨5015037,5223636⟩,
  ⟨5013625,5222272⟩,
  ⟨5012219,5220913⟩,
  ⟨5010817,5219559⟩,
  ⟨5009420,5218210⟩,
  ⟨5008028,5216864⟩,
  ⟨5006640,5215524⟩,
  ⟨5005257,5214188⟩,
  ⟨5003878,5212856⟩,
  ⟨5002504,5211529⟩,
  ⟨5001135,5210207⟩,
  ⟨4999770,5208888⟩,
  ⟨4998410,5207574⟩,
  ⟨4997054,5206265⟩,
  ⟨4995702,5204960⟩,
  ⟨4994355,5203658⟩,
  ⟨4993012,5202362⟩
]

theorem screenA148300Block00256_00288 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00256 screenA148300Boundary00288 screenA148300Rows00256_00288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 256 screenA148300Rows00256_00288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows00288_00320 : List CellEndpoint := [
  ⟨4991673,5201069⟩,
  ⟨4990339,5199781⟩,
  ⟨4989009,5198496⟩,
  ⟨4987683,5197216⟩,
  ⟨4986362,5195940⟩,
  ⟨4985045,5194668⟩,
  ⟨4983731,5193400⟩,
  ⟨4982422,5192136⟩,
  ⟨4981117,5190877⟩,
  ⟨4979816,5189621⟩,
  ⟨4978519,5188369⟩,
  ⟨4977227,5187120⟩,
  ⟨4975938,5185876⟩,
  ⟨4974653,5184636⟩,
  ⟨4973372,5183399⟩,
  ⟨4972095,5182167⟩,
  ⟨4970822,5180938⟩,
  ⟨4969552,5179713⟩,
  ⟨4968287,5178491⟩,
  ⟨4967025,5177274⟩,
  ⟨4965767,5176060⟩,
  ⟨4964513,5174849⟩,
  ⟨4963263,5173642⟩,
  ⟨4962016,5172439⟩,
  ⟨4960773,5171240⟩,
  ⟨4959534,5170044⟩,
  ⟨4958298,5168852⟩,
  ⟨4957067,5167663⟩,
  ⟨4955838,5166478⟩,
  ⟨4954613,5165296⟩,
  ⟨4953392,5164118⟩,
  ⟨4952175,5162943⟩
]

theorem screenA148300Block00288_00320 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00288 screenA148300Boundary00320 screenA148300Rows00288_00320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 288 screenA148300Rows00288_00320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows00320_00352 : List CellEndpoint := [
  ⟨4950960,5161771⟩,
  ⟨4949750,5160603⟩,
  ⟨4948543,5159439⟩,
  ⟨4947339,5158277⟩,
  ⟨4946139,5157119⟩,
  ⟨4944942,5155965⟩,
  ⟨4943748,5154814⟩,
  ⟨4942558,5153666⟩,
  ⟨4941372,5152521⟩,
  ⟨4940188,5151379⟩,
  ⟨4939008,5150241⟩,
  ⟨4937831,5149106⟩,
  ⟨4936658,5147974⟩,
  ⟨4935488,5146845⟩,
  ⟨4934321,5145720⟩,
  ⟨4933157,5144597⟩,
  ⟨4931996,5143478⟩,
  ⟨4930839,5142362⟩,
  ⟨4929685,5141249⟩,
  ⟨4928534,5140139⟩,
  ⟨4927386,5139032⟩,
  ⟨4926241,5137928⟩,
  ⟨4925099,5136827⟩,
  ⟨4923961,5135729⟩,
  ⟨4922825,5134634⟩,
  ⟨4921693,5133542⟩,
  ⟨4920563,5132453⟩,
  ⟨4919437,5131367⟩,
  ⟨4918313,5130284⟩,
  ⟨4917193,5129203⟩,
  ⟨4916075,5128126⟩,
  ⟨4914961,5127051⟩
]

theorem screenA148300Block00320_00352 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00320 screenA148300Boundary00352 screenA148300Rows00320_00352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 320 screenA148300Rows00320_00352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows00352_00384 : List CellEndpoint := [
  ⟨4913849,5125979⟩,
  ⟨4912740,5124910⟩,
  ⟨4911634,5123844⟩,
  ⟨4910531,5122781⟩,
  ⟨4909431,5121720⟩,
  ⟨4908334,5120663⟩,
  ⟨4907239,5119608⟩,
  ⟨4906148,5118555⟩,
  ⟨4905059,5117506⟩,
  ⟨4903973,5116459⟩,
  ⟨4902890,5115415⟩,
  ⟨4901809,5114374⟩,
  ⟨4900731,5113335⟩,
  ⟨4899656,5112299⟩,
  ⟨4898584,5111265⟩,
  ⟨4897514,5110234⟩,
  ⟨4896447,5109206⟩,
  ⟨4895383,5108180⟩,
  ⟨4894321,5107157⟩,
  ⟨4893263,5106137⟩,
  ⟨4892206,5105119⟩,
  ⟨4891152,5104104⟩,
  ⟨4890101,5103091⟩,
  ⟨4889053,5102080⟩,
  ⟨4888007,5101073⟩,
  ⟨4886964,5100067⟩,
  ⟨4885923,5099064⟩,
  ⟨4884884,5098064⟩,
  ⟨4883849,5097066⟩,
  ⟨4882815,5096070⟩,
  ⟨4881785,5095077⟩,
  ⟨4880756,5094087⟩
]

theorem screenA148300Block00352_00384 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00352 screenA148300Boundary00384 screenA148300Rows00352_00384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 352 screenA148300Rows00352_00384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows00384_00416 : List CellEndpoint := [
  ⟨4879731,5093098⟩,
  ⟨4878707,5092113⟩,
  ⟨4877686,5091129⟩,
  ⟨4876668,5090148⟩,
  ⟨4875652,5089169⟩,
  ⟨4874638,5088193⟩,
  ⟨4873627,5087219⟩,
  ⟨4872618,5086247⟩,
  ⟨4871612,5085278⟩,
  ⟨4870608,5084310⟩,
  ⟨4869606,5083345⟩,
  ⟨4868607,5082383⟩,
  ⟨4867609,5081423⟩,
  ⟨4866615,5080464⟩,
  ⟨4865622,5079509⟩,
  ⟨4864632,5078555⟩,
  ⟨4863644,5077604⟩,
  ⟨4862659,5076654⟩,
  ⟨4861675,5075707⟩,
  ⟨4860694,5074763⟩,
  ⟨4859716,5073820⟩,
  ⟨4858739,5072880⟩,
  ⟨4857765,5071941⟩,
  ⟨4856792,5071005⟩,
  ⟨4855822,5070071⟩,
  ⟨4854855,5069139⟩,
  ⟨4853889,5068210⟩,
  ⟨4852926,5067282⟩,
  ⟨4851964,5066356⟩,
  ⟨4851005,5065433⟩,
  ⟨4850048,5064511⟩,
  ⟨4849094,5063592⟩
]

theorem screenA148300Block00384_00416 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00384 screenA148300Boundary00416 screenA148300Rows00384_00416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 384 screenA148300Rows00384_00416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows00416_00448 : List CellEndpoint := [
  ⟨4848141,5062675⟩,
  ⟨4847190,5061760⟩,
  ⟨4846242,5060846⟩,
  ⟨4845295,5059935⟩,
  ⟨4844351,5059026⟩,
  ⟨4843409,5058119⟩,
  ⟨4842468,5057214⟩,
  ⟨4841530,5056311⟩,
  ⟨4840594,5055410⟩,
  ⟨4839660,5054510⟩,
  ⟨4838728,5053613⟩,
  ⟨4837798,5052718⟩,
  ⟨4836870,5051825⟩,
  ⟨4835944,5050933⟩,
  ⟨4835020,5050044⟩,
  ⟨4834098,5049156⟩,
  ⟨4833178,5048271⟩,
  ⟨4832259,5047387⟩,
  ⟨4831343,5046505⟩,
  ⟨4830429,5045625⟩,
  ⟨4829517,5044747⟩,
  ⟨4828606,5043871⟩,
  ⟨4827698,5042997⟩,
  ⟨4826791,5042124⟩,
  ⟨4825886,5041253⟩,
  ⟨4824984,5040385⟩,
  ⟨4824083,5039518⟩,
  ⟨4823184,5038653⟩,
  ⟨4822287,5037789⟩,
  ⟨4821391,5036928⟩,
  ⟨4820498,5036068⟩,
  ⟨4819606,5035210⟩
]

theorem screenA148300Block00416_00448 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00416 screenA148300Boundary00448 screenA148300Rows00416_00448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 416 screenA148300Rows00416_00448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows00448_00480 : List CellEndpoint := [
  ⟨4818716,5034354⟩,
  ⟨4817828,5033500⟩,
  ⟨4816942,5032647⟩,
  ⟨4816058,5031796⟩,
  ⟨4815176,5030947⟩,
  ⟨4814295,5030100⟩,
  ⟨4813416,5029254⟩,
  ⟨4812539,5028410⟩,
  ⟨4811663,5027568⟩,
  ⟨4810790,5026727⟩,
  ⟨4809918,5025889⟩,
  ⟨4809048,5025052⟩,
  ⟨4808180,5024216⟩,
  ⟨4807313,5023383⟩,
  ⟨4806448,5022551⟩,
  ⟨4805585,5021720⟩,
  ⟨4804723,5020892⟩,
  ⟨4803864,5020064⟩,
  ⟨4803006,5019239⟩,
  ⟨4802149,5018415⟩,
  ⟨4801295,5017593⟩,
  ⟨4800442,5016773⟩,
  ⟨4799590,5015954⟩,
  ⟨4798741,5015137⟩,
  ⟨4797893,5014321⟩,
  ⟨4797046,5013507⟩,
  ⟨4796202,5012695⟩,
  ⟨4795359,5011884⟩,
  ⟨4794517,5011075⟩,
  ⟨4793678,5010267⟩,
  ⟨4792839,5009461⟩,
  ⟨4792003,5008656⟩
]

theorem screenA148300Block00448_00480 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00448 screenA148300Boundary00480 screenA148300Rows00448_00480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 448 screenA148300Rows00448_00480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows00480_00512 : List CellEndpoint := [
  ⟨4791168,5007853⟩,
  ⟨4790335,5007052⟩,
  ⟨4789503,5006252⟩,
  ⟨4788673,5005454⟩,
  ⟨4787844,5004657⟩,
  ⟨4787017,5003862⟩,
  ⟨4786192,5003068⟩,
  ⟨4785368,5002276⟩,
  ⟨4784545,5001485⟩,
  ⟨4783725,5000696⟩,
  ⟨4782905,4999908⟩,
  ⟨4782088,4999122⟩,
  ⟨4781271,4998337⟩,
  ⟨4780457,4997554⟩,
  ⟨4779644,4996772⟩,
  ⟨4778832,4995992⟩,
  ⟨4778022,4995213⟩,
  ⟨4777213,4994435⟩,
  ⟨4776406,4993659⟩,
  ⟨4775601,4992885⟩,
  ⟨4774797,4992112⟩,
  ⟨4773994,4991340⟩,
  ⟨4773193,4990570⟩,
  ⟨4772393,4989801⟩,
  ⟨4771595,4989034⟩,
  ⟨4770798,4988268⟩,
  ⟨4770003,4987503⟩,
  ⟨4769209,4986740⟩,
  ⟨4768416,4985978⟩,
  ⟨4767625,4985218⟩,
  ⟨4766836,4984459⟩,
  ⟨4766047,4983701⟩
]

theorem screenA148300Block00480_00512 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00480 screenA148300Boundary00512 screenA148300Rows00480_00512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 480 screenA148300Rows00480_00512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows00000_00064 : List CellEndpoint := screenA148300Rows00000_00032++screenA148300Rows00032_00064
theorem screenA148300Block00000_00064 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00000 screenA148300Boundary00064 screenA148300Rows00000_00064 :=
  screenA148300Block00000_00032.append screenA148300Block00032_00064

def screenA148300Rows00064_00128 : List CellEndpoint := screenA148300Rows00064_00096++screenA148300Rows00096_00128
theorem screenA148300Block00064_00128 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00064 screenA148300Boundary00128 screenA148300Rows00064_00128 :=
  screenA148300Block00064_00096.append screenA148300Block00096_00128

def screenA148300Rows00000_00128 : List CellEndpoint := screenA148300Rows00000_00064++screenA148300Rows00064_00128
theorem screenA148300Block00000_00128 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00000 screenA148300Boundary00128 screenA148300Rows00000_00128 :=
  screenA148300Block00000_00064.append screenA148300Block00064_00128

def screenA148300Rows00128_00192 : List CellEndpoint := screenA148300Rows00128_00160++screenA148300Rows00160_00192
theorem screenA148300Block00128_00192 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00128 screenA148300Boundary00192 screenA148300Rows00128_00192 :=
  screenA148300Block00128_00160.append screenA148300Block00160_00192

def screenA148300Rows00192_00256 : List CellEndpoint := screenA148300Rows00192_00224++screenA148300Rows00224_00256
theorem screenA148300Block00192_00256 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00192 screenA148300Boundary00256 screenA148300Rows00192_00256 :=
  screenA148300Block00192_00224.append screenA148300Block00224_00256

def screenA148300Rows00128_00256 : List CellEndpoint := screenA148300Rows00128_00192++screenA148300Rows00192_00256
theorem screenA148300Block00128_00256 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00128 screenA148300Boundary00256 screenA148300Rows00128_00256 :=
  screenA148300Block00128_00192.append screenA148300Block00192_00256

def screenA148300Rows00000_00256 : List CellEndpoint := screenA148300Rows00000_00128++screenA148300Rows00128_00256
theorem screenA148300Block00000_00256 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00000 screenA148300Boundary00256 screenA148300Rows00000_00256 :=
  screenA148300Block00000_00128.append screenA148300Block00128_00256

def screenA148300Rows00256_00320 : List CellEndpoint := screenA148300Rows00256_00288++screenA148300Rows00288_00320
theorem screenA148300Block00256_00320 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00256 screenA148300Boundary00320 screenA148300Rows00256_00320 :=
  screenA148300Block00256_00288.append screenA148300Block00288_00320

def screenA148300Rows00320_00384 : List CellEndpoint := screenA148300Rows00320_00352++screenA148300Rows00352_00384
theorem screenA148300Block00320_00384 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00320 screenA148300Boundary00384 screenA148300Rows00320_00384 :=
  screenA148300Block00320_00352.append screenA148300Block00352_00384

def screenA148300Rows00256_00384 : List CellEndpoint := screenA148300Rows00256_00320++screenA148300Rows00320_00384
theorem screenA148300Block00256_00384 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00256 screenA148300Boundary00384 screenA148300Rows00256_00384 :=
  screenA148300Block00256_00320.append screenA148300Block00320_00384

def screenA148300Rows00384_00448 : List CellEndpoint := screenA148300Rows00384_00416++screenA148300Rows00416_00448
theorem screenA148300Block00384_00448 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00384 screenA148300Boundary00448 screenA148300Rows00384_00448 :=
  screenA148300Block00384_00416.append screenA148300Block00416_00448

def screenA148300Rows00448_00512 : List CellEndpoint := screenA148300Rows00448_00480++screenA148300Rows00480_00512
theorem screenA148300Block00448_00512 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00448 screenA148300Boundary00512 screenA148300Rows00448_00512 :=
  screenA148300Block00448_00480.append screenA148300Block00480_00512

def screenA148300Rows00384_00512 : List CellEndpoint := screenA148300Rows00384_00448++screenA148300Rows00448_00512
theorem screenA148300Block00384_00512 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00384 screenA148300Boundary00512 screenA148300Rows00384_00512 :=
  screenA148300Block00384_00448.append screenA148300Block00448_00512

def screenA148300Rows00256_00512 : List CellEndpoint := screenA148300Rows00256_00384++screenA148300Rows00384_00512
theorem screenA148300Block00256_00512 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00256 screenA148300Boundary00512 screenA148300Rows00256_00512 :=
  screenA148300Block00256_00384.append screenA148300Block00384_00512

def screenA148300Rows00000_00512 : List CellEndpoint := screenA148300Rows00000_00256++screenA148300Rows00256_00512
theorem screenA148300Block00000_00512 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00000 screenA148300Boundary00512 screenA148300Rows00000_00512 :=
  screenA148300Block00000_00256.append screenA148300Block00256_00512

end V8.RealModel.ScreenGrid
