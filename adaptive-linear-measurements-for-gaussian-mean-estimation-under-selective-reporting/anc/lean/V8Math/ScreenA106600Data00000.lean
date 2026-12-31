import V8Math.ScreenA106600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA106600Rows00000_00032 : List CellEndpoint := [
  ⟨6802928,8000000⟩,
  ⟨6600398,6959409⟩,
  ⟨6479115,6761382⟩,
  ⟨6391727,6642918⟩,
  ⟨6323150,6557622⟩,
  ⟨6266586,6490722⟩,
  ⟨6218379,6435567⟩,
  ⟨6176330,6388579⟩,
  ⟨6139012,6347607⟩,
  ⟨6105446,6311256⟩,
  ⟨6074930,6278569⟩,
  ⟨6046943,6248859⟩,
  ⟨6021088,6221618⟩,
  ⟨5997056,6196458⟩,
  ⟨5974600,6173076⟩,
  ⟨5953520,6151232⟩,
  ⟨5933655,6130731⟩,
  ⟨5914867,6111414⟩,
  ⟨5897043,6093147⟩,
  ⟨5880085,6075821⟩,
  ⟨5863913,6059340⟩,
  ⟨5848453,6043623⟩,
  ⟨5833644,6028601⟩,
  ⟨5819432,6014214⟩,
  ⟨5805770,6000409⟩,
  ⟨5792614,5987138⟩,
  ⟨5779928,5974362⟩,
  ⟨5767679,5962044⟩,
  ⟨5755836,5950151⟩,
  ⟨5744373,5938653⟩,
  ⟨5733265,5927526⟩,
  ⟨5722490,5916744⟩
]

theorem screenA106600Block00000_00032 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00000 screenA106600Boundary00032 screenA106600Rows00000_00032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 0 screenA106600Rows00000_00032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows00032_00064 : List CellEndpoint := [
  ⟨5712029,5906287⟩,
  ⟨5701862,5896135⟩,
  ⟨5691974,5886270⟩,
  ⟨5682348,5876676⟩,
  ⟨5672972,5867338⟩,
  ⟨5663832,5858242⟩,
  ⟨5654915,5849376⟩,
  ⟨5646212,5840728⟩,
  ⟨5637711,5832287⟩,
  ⟨5629403,5824044⟩,
  ⟨5621280,5815989⟩,
  ⟨5613333,5808112⟩,
  ⟨5605554,5800408⟩,
  ⟨5597936,5792867⟩,
  ⟨5590473,5785482⟩,
  ⟨5583157,5778248⟩,
  ⟨5575984,5771158⟩,
  ⟨5568947,5764206⟩,
  ⟨5562041,5757387⟩,
  ⟨5555261,5750695⟩,
  ⟨5548603,5744126⟩,
  ⟨5542062,5737676⟩,
  ⟨5535635,5731339⟩,
  ⟨5529316,5725112⟩,
  ⟨5523102,5718991⟩,
  ⟨5516990,5712972⟩,
  ⟨5510976,5707053⟩,
  ⟨5505057,5701228⟩,
  ⟨5499230,5695496⟩,
  ⟨5493492,5689854⟩,
  ⟨5487841,5684298⟩,
  ⟨5482273,5678826⟩
]

theorem screenA106600Block00032_00064 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00032 screenA106600Boundary00064 screenA106600Rows00032_00064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 32 screenA106600Rows00032_00064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows00064_00096 : List CellEndpoint := [
  ⟨5476786,5673435⟩,
  ⟨5471378,5668123⟩,
  ⟨5466047,5662888⟩,
  ⟨5460789,5657727⟩,
  ⟨5455604,5652638⟩,
  ⟨5450489,5647619⟩,
  ⟨5445441,5642668⟩,
  ⟨5440460,5637783⟩,
  ⟨5435544,5632963⟩,
  ⟨5430690,5628205⟩,
  ⟨5425898,5623509⟩,
  ⟨5421165,5618872⟩,
  ⟨5416490,5614292⟩,
  ⟨5411872,5609769⟩,
  ⟨5407309,5605301⟩,
  ⟨5402800,5600887⟩,
  ⟨5398343,5596525⟩,
  ⟨5393938,5592214⟩,
  ⟨5389582,5587953⟩,
  ⟨5385276,5583740⟩,
  ⟨5381017,5579575⟩,
  ⟨5376805,5575457⟩,
  ⟨5372639,5571383⟩,
  ⟨5368518,5567355⟩,
  ⟨5364439,5563369⟩,
  ⟨5360404,5559426⟩,
  ⟨5356411,5555524⟩,
  ⟨5352458,5551663⟩,
  ⟨5348545,5547841⟩,
  ⟨5344672,5544059⟩,
  ⟨5340837,5540314⟩,
  ⟨5337039,5536607⟩
]

theorem screenA106600Block00064_00096 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00064 screenA106600Boundary00096 screenA106600Rows00064_00096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 64 screenA106600Rows00064_00096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows00096_00128 : List CellEndpoint := [
  ⟨5333279,5532936⟩,
  ⟨5329554,5529301⟩,
  ⟨5325865,5525701⟩,
  ⟨5322211,5522135⟩,
  ⟨5318591,5518604⟩,
  ⟨5315004,5515105⟩,
  ⟨5311450,5511638⟩,
  ⟨5307928,5508204⟩,
  ⟨5304437,5504800⟩,
  ⟨5300978,5501427⟩,
  ⟨5297549,5498085⟩,
  ⟨5294149,5494771⟩,
  ⟨5290779,5491487⟩,
  ⟨5287438,5488231⟩,
  ⟨5284125,5485003⟩,
  ⟨5280840,5481803⟩,
  ⟨5277582,5478629⟩,
  ⟨5274351,5475482⟩,
  ⟨5271147,5472361⟩,
  ⟨5267968,5469266⟩,
  ⟨5264815,5466196⟩,
  ⟨5261687,5463150⟩,
  ⟨5258583,5460129⟩,
  ⟨5255504,5457132⟩,
  ⟨5252449,5454158⟩,
  ⟨5249417,5451208⟩,
  ⟨5246409,5448280⟩,
  ⟨5243423,5445375⟩,
  ⟨5240459,5442492⟩,
  ⟨5237518,5439630⟩,
  ⟨5234598,5436790⟩,
  ⟨5231700,5433971⟩
]

theorem screenA106600Block00096_00128 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00096 screenA106600Boundary00128 screenA106600Rows00096_00128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 96 screenA106600Rows00096_00128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows00128_00160 : List CellEndpoint := [
  ⟨5228823,5431173⟩,
  ⟨5225966,5428395⟩,
  ⟨5223130,5425638⟩,
  ⟨5220315,5422900⟩,
  ⟨5217518,5420182⟩,
  ⟨5214742,5417483⟩,
  ⟨5211985,5414802⟩,
  ⟨5209247,5412141⟩,
  ⟨5206527,5409498⟩,
  ⟨5203826,5406873⟩,
  ⟨5201143,5404266⟩,
  ⟨5198478,5401677⟩,
  ⟨5195831,5399105⟩,
  ⟨5193202,5396551⟩,
  ⟨5190589,5394013⟩,
  ⟨5187994,5391492⟩,
  ⟨5185415,5388987⟩,
  ⟨5182853,5386499⟩,
  ⟨5180307,5384027⟩,
  ⟨5177777,5381570⟩,
  ⟨5175263,5379129⟩,
  ⟨5172765,5376704⟩,
  ⟨5170282,5374294⟩,
  ⟨5167815,5371898⟩,
  ⟨5165362,5369518⟩,
  ⟨5162925,5367152⟩,
  ⟨5160502,5364801⟩,
  ⟨5158094,5362464⟩,
  ⟨5155700,5360141⟩,
  ⟨5153320,5357832⟩,
  ⟨5150954,5355536⟩,
  ⟨5148602,5353254⟩
]

theorem screenA106600Block00128_00160 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00128 screenA106600Boundary00160 screenA106600Rows00128_00160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 128 screenA106600Rows00128_00160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows00160_00192 : List CellEndpoint := [
  ⟨5146264,5350986⟩,
  ⟨5143939,5348731⟩,
  ⟨5141628,5346489⟩,
  ⟨5139330,5344260⟩,
  ⟨5137044,5342043⟩,
  ⟨5134772,5339839⟩,
  ⟨5132512,5337648⟩,
  ⟨5130265,5335469⟩,
  ⟨5128031,5333302⟩,
  ⟨5125808,5331147⟩,
  ⟨5123598,5329005⟩,
  ⟨5121400,5326873⟩,
  ⟨5119213,5324754⟩,
  ⟨5117039,5322646⟩,
  ⟨5114876,5320549⟩,
  ⟨5112724,5318464⟩,
  ⟨5110584,5316390⟩,
  ⟨5108455,5314327⟩,
  ⟨5106337,5312274⟩,
  ⟨5104230,5310233⟩,
  ⟨5102134,5308202⟩,
  ⟨5100049,5306181⟩,
  ⟨5097974,5304171⟩,
  ⟨5095910,5302171⟩,
  ⟨5093857,5300182⟩,
  ⟨5091813,5298202⟩,
  ⟨5089780,5296233⟩,
  ⟨5087757,5294273⟩,
  ⟨5085744,5292324⟩,
  ⟨5083740,5290383⟩,
  ⟨5081747,5288453⟩,
  ⟨5079763,5286532⟩
]

theorem screenA106600Block00160_00192 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00160 screenA106600Boundary00192 screenA106600Rows00160_00192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 160 screenA106600Rows00160_00192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows00192_00224 : List CellEndpoint := [
  ⟨5077789,5284620⟩,
  ⟨5075824,5282718⟩,
  ⟨5073869,5280825⟩,
  ⟨5071923,5278940⟩,
  ⟨5069986,5277065⟩,
  ⟨5068059,5275199⟩,
  ⟨5066140,5273342⟩,
  ⟨5064230,5271493⟩,
  ⟨5062329,5269653⟩,
  ⟨5060437,5267822⟩,
  ⟨5058554,5265999⟩,
  ⟨5056679,5264185⟩,
  ⟨5054813,5262378⟩,
  ⟨5052955,5260581⟩,
  ⟨5051106,5258791⟩,
  ⟨5049265,5257009⟩,
  ⟨5047432,5255236⟩,
  ⟨5045607,5253470⟩,
  ⟨5043790,5251712⟩,
  ⟨5041981,5249963⟩,
  ⟨5040180,5248220⟩,
  ⟨5038387,5246486⟩,
  ⟨5036602,5244759⟩,
  ⟨5034825,5243039⟩,
  ⟨5033055,5241327⟩,
  ⟨5031292,5239623⟩,
  ⟨5029537,5237926⟩,
  ⟨5027790,5236236⟩,
  ⟨5026050,5234553⟩,
  ⟨5024317,5232877⟩,
  ⟨5022591,5231208⟩,
  ⟨5020873,5229547⟩
]

theorem screenA106600Block00192_00224 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00192 screenA106600Boundary00224 screenA106600Rows00192_00224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 192 screenA106600Rows00192_00224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows00224_00256 : List CellEndpoint := [
  ⟨5019162,5227892⟩,
  ⟨5017458,5226244⟩,
  ⟨5015760,5224603⟩,
  ⟨5014070,5222969⟩,
  ⟨5012387,5221342⟩,
  ⟨5010710,5219721⟩,
  ⟨5009040,5218106⟩,
  ⟨5007377,5216499⟩,
  ⟨5005720,5214897⟩,
  ⟨5004070,5213303⟩,
  ⟨5002427,5211714⟩,
  ⟨5000790,5210132⟩,
  ⟨4999159,5208556⟩,
  ⟨4997535,5206987⟩,
  ⟨4995917,5205423⟩,
  ⟨4994306,5203866⟩,
  ⟨4992701,5202315⟩,
  ⟨4991101,5200769⟩,
  ⟨4989508,5199230⟩,
  ⟨4987921,5197697⟩,
  ⟨4986340,5196169⟩,
  ⟨4984765,5194648⟩,
  ⟨4983196,5193132⟩,
  ⟨4981633,5191622⟩,
  ⟨4980076,5190117⟩,
  ⟨4978524,5188618⟩,
  ⟨4976979,5187125⟩,
  ⟨4975438,5185638⟩,
  ⟨4973904,5184155⟩,
  ⟨4972375,5182679⟩,
  ⟨4970852,5181208⟩,
  ⟨4969334,5179742⟩
]

theorem screenA106600Block00224_00256 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00224 screenA106600Boundary00256 screenA106600Rows00224_00256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 224 screenA106600Rows00224_00256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows00256_00288 : List CellEndpoint := [
  ⟨4967822,5178281⟩,
  ⟨4966315,5176826⟩,
  ⟨4964814,5175376⟩,
  ⟨4963318,5173932⟩,
  ⟨4961827,5172492⟩,
  ⟨4960342,5171058⟩,
  ⟨4958861,5169629⟩,
  ⟨4957386,5168205⟩,
  ⟨4955917,5166786⟩,
  ⟨4954452,5165371⟩,
  ⟨4952992,5163962⟩,
  ⟨4951538,5162558⟩,
  ⟨4950088,5161159⟩,
  ⟨4948644,5159765⟩,
  ⟨4947204,5158375⟩,
  ⟨4945770,5156990⟩,
  ⟨4944340,5155610⟩,
  ⟨4942915,5154235⟩,
  ⟨4941495,5152864⟩,
  ⟨4940080,5151498⟩,
  ⟨4938669,5150137⟩,
  ⟨4937263,5148780⟩,
  ⟨4935862,5147428⟩,
  ⟨4934466,5146080⟩,
  ⟨4933074,5144737⟩,
  ⟨4931686,5143398⟩,
  ⟨4930303,5142064⟩,
  ⟨4928925,5140734⟩,
  ⟨4927551,5139408⟩,
  ⟨4926182,5138087⟩,
  ⟨4924817,5136770⟩,
  ⟨4923457,5135458⟩
]

theorem screenA106600Block00256_00288 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00256 screenA106600Boundary00288 screenA106600Rows00256_00288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 256 screenA106600Rows00256_00288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows00288_00320 : List CellEndpoint := [
  ⟨4922100,5134149⟩,
  ⟨4920749,5132845⟩,
  ⟨4919401,5131545⟩,
  ⟨4918058,5130249⟩,
  ⟨4916719,5128958⟩,
  ⟨4915384,5127670⟩,
  ⟨4914054,5126387⟩,
  ⟨4912727,5125107⟩,
  ⟨4911405,5123832⟩,
  ⟨4910087,5122561⟩,
  ⟨4908773,5121293⟩,
  ⟨4907463,5120030⟩,
  ⟨4906157,5118771⟩,
  ⟨4904855,5117515⟩,
  ⟨4903557,5116263⟩,
  ⟨4902263,5115015⟩,
  ⟨4900973,5113771⟩,
  ⟨4899687,5112531⟩,
  ⟨4898405,5111295⟩,
  ⟨4897126,5110062⟩,
  ⟨4895852,5108833⟩,
  ⟨4894581,5107608⟩,
  ⟨4893314,5106386⟩,
  ⟨4892051,5105169⟩,
  ⟨4890791,5103954⟩,
  ⟨4889536,5102744⟩,
  ⟨4888284,5101537⟩,
  ⟨4887035,5100333⟩,
  ⟨4885790,5099133⟩,
  ⟨4884549,5097937⟩,
  ⟨4883312,5096744⟩,
  ⟨4882078,5095555⟩
]

theorem screenA106600Block00288_00320 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00288 screenA106600Boundary00320 screenA106600Rows00288_00320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 288 screenA106600Rows00288_00320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows00320_00352 : List CellEndpoint := [
  ⟨4880848,5094369⟩,
  ⟨4879621,5093186⟩,
  ⟨4878397,5092007⟩,
  ⟨4877178,5090831⟩,
  ⟨4875961,5089659⟩,
  ⟨4874749,5088490⟩,
  ⟨4873539,5087325⟩,
  ⟨4872333,5086162⟩,
  ⟨4871130,5085004⟩,
  ⟨4869931,5083848⟩,
  ⟨4868735,5082695⟩,
  ⟨4867543,5081546⟩,
  ⟨4866354,5080400⟩,
  ⟨4865168,5079258⟩,
  ⟨4863985,5078118⟩,
  ⟨4862806,5076982⟩,
  ⟨4861629,5075849⟩,
  ⟨4860456,5074718⟩,
  ⟨4859287,5073591⟩,
  ⟨4858120,5072468⟩,
  ⟨4856957,5071347⟩,
  ⟨4855797,5070229⟩,
  ⟨4854639,5069114⟩,
  ⟨4853485,5068003⟩,
  ⟨4852335,5066894⟩,
  ⟨4851187,5065788⟩,
  ⟨4850042,5064686⟩,
  ⟨4848900,5063586⟩,
  ⟨4847762,5062489⟩,
  ⟨4846626,5061395⟩,
  ⟨4845493,5060304⟩,
  ⟨4844363,5059216⟩
]

theorem screenA106600Block00320_00352 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00320 screenA106600Boundary00352 screenA106600Rows00320_00352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 320 screenA106600Rows00320_00352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows00352_00384 : List CellEndpoint := [
  ⟨4843237,5058131⟩,
  ⟨4842113,5057049⟩,
  ⟨4840992,5055969⟩,
  ⟨4839874,5054893⟩,
  ⟨4838759,5053819⟩,
  ⟨4837647,5052748⟩,
  ⟨4836538,5051680⟩,
  ⟨4835431,5050614⟩,
  ⟨4834327,5049551⟩,
  ⟨4833227,5048491⟩,
  ⟨4832129,5047434⟩,
  ⟨4831033,5046380⟩,
  ⟨4829941,5045328⟩,
  ⟨4828851,5044279⟩,
  ⟨4827764,5043232⟩,
  ⟨4826680,5042188⟩,
  ⟨4825599,5041147⟩,
  ⟨4824520,5040108⟩,
  ⟨4823444,5039072⟩,
  ⟨4822370,5038039⟩,
  ⟨4821300,5037008⟩,
  ⟨4820232,5035980⟩,
  ⟨4819166,5034954⟩,
  ⟨4818103,5033931⟩,
  ⟨4817043,5032911⟩,
  ⟨4815985,5031893⟩,
  ⟨4814930,5030877⟩,
  ⟨4813878,5029864⟩,
  ⟨4812828,5028854⟩,
  ⟨4811780,5027845⟩,
  ⟨4810736,5026840⟩,
  ⟨4809693,5025837⟩
]

theorem screenA106600Block00352_00384 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00352 screenA106600Boundary00384 screenA106600Rows00352_00384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 352 screenA106600Rows00352_00384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows00384_00416 : List CellEndpoint := [
  ⟨4808653,5024836⟩,
  ⟨4807616,5023837⟩,
  ⟨4806581,5022841⟩,
  ⟨4805549,5021848⟩,
  ⟨4804519,5020857⟩,
  ⟨4803491,5019868⟩,
  ⟨4802466,5018881⟩,
  ⟨4801443,5017897⟩,
  ⟨4800423,5016915⟩,
  ⟨4799405,5015936⟩,
  ⟨4798389,5014959⟩,
  ⟨4797376,5013984⟩,
  ⟨4796366,5013011⟩,
  ⟨4795357,5012041⟩,
  ⟨4794351,5011073⟩,
  ⟨4793347,5010107⟩,
  ⟨4792346,5009144⟩,
  ⟨4791346,5008183⟩,
  ⟨4790350,5007223⟩,
  ⟨4789355,5006267⟩,
  ⟨4788363,5005312⟩,
  ⟨4787373,5004360⟩,
  ⟨4786385,5003409⟩,
  ⟨4785399,5002461⟩,
  ⟨4784416,5001515⟩,
  ⟨4783435,5000571⟩,
  ⟨4782456,4999630⟩,
  ⟨4781479,4998690⟩,
  ⟨4780504,4997753⟩,
  ⟨4779532,4996818⟩,
  ⟨4778562,4995884⟩,
  ⟨4777593,4994953⟩
]

theorem screenA106600Block00384_00416 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00384 screenA106600Boundary00416 screenA106600Rows00384_00416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 384 screenA106600Rows00384_00416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows00416_00448 : List CellEndpoint := [
  ⟨4776628,4994024⟩,
  ⟨4775664,4993097⟩,
  ⟨4774702,4992172⟩,
  ⟨4773742,4991249⟩,
  ⟨4772785,4990329⟩,
  ⟨4771830,4989410⟩,
  ⟨4770876,4988493⟩,
  ⟨4769925,4987578⟩,
  ⟨4768976,4986666⟩,
  ⟨4768029,4985755⟩,
  ⟨4767084,4984846⟩,
  ⟨4766141,4983939⟩,
  ⟨4765200,4983035⟩,
  ⟨4764261,4982132⟩,
  ⟨4763324,4981231⟩,
  ⟨4762389,4980332⟩,
  ⟨4761456,4979435⟩,
  ⟨4760525,4978540⟩,
  ⟨4759596,4977646⟩,
  ⟨4758669,4976755⟩,
  ⟨4757744,4975866⟩,
  ⟨4756821,4974978⟩,
  ⟨4755899,4974093⟩,
  ⟨4754980,4973209⟩,
  ⟨4754063,4972327⟩,
  ⟨4753147,4971447⟩,
  ⟨4752234,4970569⟩,
  ⟨4751322,4969693⟩,
  ⟨4750412,4968818⟩,
  ⟨4749505,4967945⟩,
  ⟨4748599,4967075⟩,
  ⟨4747695,4966205⟩
]

theorem screenA106600Block00416_00448 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00416 screenA106600Boundary00448 screenA106600Rows00416_00448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 416 screenA106600Rows00416_00448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows00448_00480 : List CellEndpoint := [
  ⟨4746792,4965338⟩,
  ⟨4745892,4964473⟩,
  ⟨4744993,4963609⟩,
  ⟨4744097,4962747⟩,
  ⟨4743202,4961887⟩,
  ⟨4742309,4961029⟩,
  ⟨4741417,4960172⟩,
  ⟨4740528,4959317⟩,
  ⟨4739640,4958464⟩,
  ⟨4738754,4957613⟩,
  ⟨4737870,4956763⟩,
  ⟨4736988,4955915⟩,
  ⟨4736107,4955069⟩,
  ⟨4735228,4954224⟩,
  ⟨4734351,4953382⟩,
  ⟨4733476,4952540⟩,
  ⟨4732602,4951701⟩,
  ⟨4731730,4950863⟩,
  ⟨4730860,4950027⟩,
  ⟨4729992,4949193⟩,
  ⟨4729125,4948360⟩,
  ⟨4728260,4947529⟩,
  ⟨4727397,4946699⟩,
  ⟨4726535,4945871⟩,
  ⟨4725675,4945045⟩,
  ⟨4724817,4944220⟩,
  ⟨4723960,4943397⟩,
  ⟨4723105,4942576⟩,
  ⟨4722252,4941756⟩,
  ⟨4721400,4940938⟩,
  ⟨4720550,4940121⟩,
  ⟨4719702,4939306⟩
]

theorem screenA106600Block00448_00480 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00448 screenA106600Boundary00480 screenA106600Rows00448_00480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 448 screenA106600Rows00448_00480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows00480_00512 : List CellEndpoint := [
  ⟨4718855,4938493⟩,
  ⟨4718010,4937681⟩,
  ⟨4717166,4936871⟩,
  ⟨4716324,4936062⟩,
  ⟨4715484,4935254⟩,
  ⟨4714645,4934449⟩,
  ⟨4713808,4933645⟩,
  ⟨4712972,4932842⟩,
  ⟨4712138,4932041⟩,
  ⟨4711306,4931241⟩,
  ⟨4710475,4930443⟩,
  ⟨4709646,4929647⟩,
  ⟨4708818,4928852⟩,
  ⟨4707991,4928058⟩,
  ⟨4707167,4927266⟩,
  ⟨4706344,4926475⟩,
  ⟨4705522,4925686⟩,
  ⟨4704702,4924899⟩,
  ⟨4703883,4924113⟩,
  ⟨4703066,4923328⟩,
  ⟨4702250,4922545⟩,
  ⟨4701436,4921763⟩,
  ⟨4700624,4920982⟩,
  ⟨4699813,4920203⟩,
  ⟨4699003,4919426⟩,
  ⟨4698195,4918650⟩,
  ⟨4697388,4917875⟩,
  ⟨4696583,4917102⟩,
  ⟨4695779,4916330⟩,
  ⟨4694977,4915560⟩,
  ⟨4694176,4914791⟩,
  ⟨4693376,4914023⟩
]

theorem screenA106600Block00480_00512 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00480 screenA106600Boundary00512 screenA106600Rows00480_00512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 480 screenA106600Rows00480_00512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows00000_00064 : List CellEndpoint := screenA106600Rows00000_00032++screenA106600Rows00032_00064
theorem screenA106600Block00000_00064 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00000 screenA106600Boundary00064 screenA106600Rows00000_00064 :=
  screenA106600Block00000_00032.append screenA106600Block00032_00064

def screenA106600Rows00064_00128 : List CellEndpoint := screenA106600Rows00064_00096++screenA106600Rows00096_00128
theorem screenA106600Block00064_00128 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00064 screenA106600Boundary00128 screenA106600Rows00064_00128 :=
  screenA106600Block00064_00096.append screenA106600Block00096_00128

def screenA106600Rows00000_00128 : List CellEndpoint := screenA106600Rows00000_00064++screenA106600Rows00064_00128
theorem screenA106600Block00000_00128 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00000 screenA106600Boundary00128 screenA106600Rows00000_00128 :=
  screenA106600Block00000_00064.append screenA106600Block00064_00128

def screenA106600Rows00128_00192 : List CellEndpoint := screenA106600Rows00128_00160++screenA106600Rows00160_00192
theorem screenA106600Block00128_00192 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00128 screenA106600Boundary00192 screenA106600Rows00128_00192 :=
  screenA106600Block00128_00160.append screenA106600Block00160_00192

def screenA106600Rows00192_00256 : List CellEndpoint := screenA106600Rows00192_00224++screenA106600Rows00224_00256
theorem screenA106600Block00192_00256 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00192 screenA106600Boundary00256 screenA106600Rows00192_00256 :=
  screenA106600Block00192_00224.append screenA106600Block00224_00256

def screenA106600Rows00128_00256 : List CellEndpoint := screenA106600Rows00128_00192++screenA106600Rows00192_00256
theorem screenA106600Block00128_00256 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00128 screenA106600Boundary00256 screenA106600Rows00128_00256 :=
  screenA106600Block00128_00192.append screenA106600Block00192_00256

def screenA106600Rows00000_00256 : List CellEndpoint := screenA106600Rows00000_00128++screenA106600Rows00128_00256
theorem screenA106600Block00000_00256 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00000 screenA106600Boundary00256 screenA106600Rows00000_00256 :=
  screenA106600Block00000_00128.append screenA106600Block00128_00256

def screenA106600Rows00256_00320 : List CellEndpoint := screenA106600Rows00256_00288++screenA106600Rows00288_00320
theorem screenA106600Block00256_00320 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00256 screenA106600Boundary00320 screenA106600Rows00256_00320 :=
  screenA106600Block00256_00288.append screenA106600Block00288_00320

def screenA106600Rows00320_00384 : List CellEndpoint := screenA106600Rows00320_00352++screenA106600Rows00352_00384
theorem screenA106600Block00320_00384 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00320 screenA106600Boundary00384 screenA106600Rows00320_00384 :=
  screenA106600Block00320_00352.append screenA106600Block00352_00384

def screenA106600Rows00256_00384 : List CellEndpoint := screenA106600Rows00256_00320++screenA106600Rows00320_00384
theorem screenA106600Block00256_00384 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00256 screenA106600Boundary00384 screenA106600Rows00256_00384 :=
  screenA106600Block00256_00320.append screenA106600Block00320_00384

def screenA106600Rows00384_00448 : List CellEndpoint := screenA106600Rows00384_00416++screenA106600Rows00416_00448
theorem screenA106600Block00384_00448 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00384 screenA106600Boundary00448 screenA106600Rows00384_00448 :=
  screenA106600Block00384_00416.append screenA106600Block00416_00448

def screenA106600Rows00448_00512 : List CellEndpoint := screenA106600Rows00448_00480++screenA106600Rows00480_00512
theorem screenA106600Block00448_00512 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00448 screenA106600Boundary00512 screenA106600Rows00448_00512 :=
  screenA106600Block00448_00480.append screenA106600Block00480_00512

def screenA106600Rows00384_00512 : List CellEndpoint := screenA106600Rows00384_00448++screenA106600Rows00448_00512
theorem screenA106600Block00384_00512 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00384 screenA106600Boundary00512 screenA106600Rows00384_00512 :=
  screenA106600Block00384_00448.append screenA106600Block00448_00512

def screenA106600Rows00256_00512 : List CellEndpoint := screenA106600Rows00256_00384++screenA106600Rows00384_00512
theorem screenA106600Block00256_00512 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00256 screenA106600Boundary00512 screenA106600Rows00256_00512 :=
  screenA106600Block00256_00384.append screenA106600Block00384_00512

def screenA106600Rows00000_00512 : List CellEndpoint := screenA106600Rows00000_00256++screenA106600Rows00256_00512
theorem screenA106600Block00000_00512 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00000 screenA106600Boundary00512 screenA106600Rows00000_00512 :=
  screenA106600Block00000_00256.append screenA106600Block00256_00512

end V8.RealModel.ScreenGrid
