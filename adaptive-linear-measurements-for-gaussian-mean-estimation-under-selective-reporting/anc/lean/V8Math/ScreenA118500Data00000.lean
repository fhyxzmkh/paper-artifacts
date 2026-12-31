import V8Math.ScreenA118500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA118500Rows00000_00032 : List CellEndpoint := [
  ⟨6818448,8000000⟩,
  ⟨6616373,6974594⟩,
  ⟨6495376,6776993⟩,
  ⟨6408201,6658795⟩,
  ⟨6339793,6573697⟩,
  ⟨6283373,6506955⟩,
  ⟨6235289,6451933⟩,
  ⟨6193350,6405059⟩,
  ⟨6156131,6364189⟩,
  ⟨6122654,6327929⟩,
  ⟨6092220,6295325⟩,
  ⟨6064309,6265691⟩,
  ⟨6038525,6238520⟩,
  ⟨6014559,6213425⟩,
  ⟨5992165,6190105⟩,
  ⟨5971144,6168318⟩,
  ⟨5951335,6147871⟩,
  ⟨5932600,6128605⟩,
  ⟨5914826,6110388⟩,
  ⟨5897918,6093108⟩,
  ⟨5881792,6076672⟩,
  ⟨5866376,6060998⟩,
  ⟨5851611,6046017⟩,
  ⟨5837440,6031669⟩,
  ⟨5823818,6017902⟩,
  ⟨5810701,6004669⟩,
  ⟨5798053,5991928⟩,
  ⟨5785840,5979644⟩,
  ⟨5774032,5967784⟩,
  ⟨5762603,5956319⟩,
  ⟨5751529,5945223⟩,
  ⟨5740786,5934472⟩
]

theorem screenA118500Block00000_00032 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00000 screenA118500Boundary00032 screenA118500Rows00000_00032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 0 screenA118500Rows00000_00032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows00032_00064 : List CellEndpoint := [
  ⟨5730356,5924044⟩,
  ⟨5720221,5913921⟩,
  ⟨5710362,5904084⟩,
  ⟨5700766,5894518⟩,
  ⟨5691419,5885207⟩,
  ⟨5682306,5876137⟩,
  ⟨5673418,5867297⟩,
  ⟨5664741,5858674⟩,
  ⟨5656267,5850258⟩,
  ⟨5647985,5842039⟩,
  ⟨5639887,5834007⟩,
  ⟨5631964,5826154⟩,
  ⟨5624210,5818472⟩,
  ⟨5616616,5810953⟩,
  ⟨5609176,5803590⟩,
  ⟨5601883,5796378⟩,
  ⟨5594732,5789308⟩,
  ⟨5587718,5782377⟩,
  ⟨5580834,5775578⟩,
  ⟨5574076,5768907⟩,
  ⟨5567439,5762357⟩,
  ⟨5560919,5755926⟩,
  ⟨5554512,5749608⟩,
  ⟨5548213,5743400⟩,
  ⟨5542020,5737298⟩,
  ⟨5535927,5731297⟩,
  ⟨5529933,5725395⟩,
  ⟨5524033,5719589⟩,
  ⟨5518225,5713874⟩,
  ⟨5512506,5708249⟩,
  ⟨5506873,5702710⟩,
  ⟨5501323,5697255⟩
]

theorem screenA118500Block00032_00064 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00032 screenA118500Boundary00064 screenA118500Rows00032_00064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 32 screenA118500Rows00032_00064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows00064_00096 : List CellEndpoint := [
  ⟨5495854,5691881⟩,
  ⟨5490464,5686585⟩,
  ⟨5485150,5681366⟩,
  ⟨5479910,5676221⟩,
  ⟨5474741,5671147⟩,
  ⟨5469643,5666144⟩,
  ⟨5464612,5661208⟩,
  ⟨5459648,5656339⟩,
  ⟨5454748,5651533⟩,
  ⟨5449910,5646790⟩,
  ⟨5445134,5642109⟩,
  ⟨5440417,5637486⟩,
  ⟨5435758,5632921⟩,
  ⟨5431155,5628412⟩,
  ⟨5426607,5623958⟩,
  ⟨5422113,5619558⟩,
  ⟨5417671,5615209⟩,
  ⟨5413280,5610912⟩,
  ⟨5408940,5606664⟩,
  ⟨5404648,5602465⟩,
  ⟨5400404,5598313⟩,
  ⟨5396206,5594207⟩,
  ⟨5392054,5590147⟩,
  ⟨5387946,5586131⟩,
  ⟨5383882,5582158⟩,
  ⟨5379860,5578227⟩,
  ⟨5375880,5574338⟩,
  ⟨5371941,5570489⟩,
  ⟨5368042,5566680⟩,
  ⟨5364182,5562909⟩,
  ⟨5360360,5559176⟩,
  ⟨5356575,5555481⟩
]

theorem screenA118500Block00064_00096 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00064 screenA118500Boundary00096 screenA118500Rows00064_00096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 64 screenA118500Rows00064_00096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows00096_00128 : List CellEndpoint := [
  ⟨5352828,5551822⟩,
  ⟨5349116,5548199⟩,
  ⟨5345440,5544610⟩,
  ⟨5341798,5541056⟩,
  ⟨5338190,5537536⟩,
  ⟨5334616,5534048⟩,
  ⟨5331074,5530593⟩,
  ⟨5327564,5527169⟩,
  ⟨5324085,5523777⟩,
  ⟨5320638,5520415⟩,
  ⟨5317221,5517083⟩,
  ⟨5313833,5513781⟩,
  ⟨5310475,5510507⟩,
  ⟨5307145,5507262⟩,
  ⟨5303844,5504044⟩,
  ⟨5300570,5500854⟩,
  ⟨5297324,5497691⟩,
  ⟨5294104,5494554⟩,
  ⟨5290911,5491444⟩,
  ⟨5287743,5488358⟩,
  ⟨5284601,5485298⟩,
  ⟨5281484,5482263⟩,
  ⟨5278392,5479252⟩,
  ⟨5275324,5476264⟩,
  ⟨5272279,5473300⟩,
  ⟨5269258,5470360⟩,
  ⟨5266260,5467442⟩,
  ⟨5263285,5464546⟩,
  ⟨5260332,5461672⟩,
  ⟨5257401,5458820⟩,
  ⟨5254492,5455990⟩,
  ⟨5251604,5453180⟩
]

theorem screenA118500Block00096_00128 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00096 screenA118500Boundary00128 screenA118500Rows00096_00128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 96 screenA118500Rows00096_00128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows00128_00160 : List CellEndpoint := [
  ⟨5248737,5450391⟩,
  ⟨5245890,5447623⟩,
  ⟨5243065,5444874⟩,
  ⟨5240259,5442146⟩,
  ⟨5237473,5439436⟩,
  ⟨5234706,5436746⟩,
  ⟨5231959,5434075⟩,
  ⟨5229230,5431423⟩,
  ⟨5226521,5428789⟩,
  ⟨5223829,5426173⟩,
  ⟨5221156,5423575⟩,
  ⟨5218501,5420994⟩,
  ⟨5215863,5418431⟩,
  ⟨5213243,5415885⟩,
  ⟨5210640,5413355⟩,
  ⟨5208054,5410843⟩,
  ⟨5205484,5408347⟩,
  ⟨5202931,5405867⟩,
  ⟨5200395,5403403⟩,
  ⟨5197874,5400955⟩,
  ⟨5195369,5398522⟩,
  ⟨5192880,5396105⟩,
  ⟨5190406,5393703⟩,
  ⟨5187948,5391316⟩,
  ⟨5185504,5388943⟩,
  ⟨5183076,5386585⟩,
  ⟨5180662,5384242⟩,
  ⟨5178262,5381913⟩,
  ⟨5175877,5379598⟩,
  ⟨5173506,5377297⟩,
  ⟨5171149,5375009⟩,
  ⟨5168806,5372735⟩
]

theorem screenA118500Block00128_00160 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00128 screenA118500Boundary00160 screenA118500Rows00128_00160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 128 screenA118500Rows00128_00160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows00160_00192 : List CellEndpoint := [
  ⟨5166476,5370474⟩,
  ⟨5164160,5368227⟩,
  ⟨5161857,5365992⟩,
  ⟨5159567,5363771⟩,
  ⟨5157290,5361562⟩,
  ⟨5155026,5359366⟩,
  ⟨5152775,5357182⟩,
  ⟨5150536,5355010⟩,
  ⟨5148310,5352851⟩,
  ⟨5146095,5350704⟩,
  ⟨5143893,5348568⟩,
  ⟨5141703,5346444⟩,
  ⟨5139525,5344332⟩,
  ⟨5137358,5342231⟩,
  ⟨5135203,5340142⟩,
  ⟨5133060,5338064⟩,
  ⟨5130927,5335997⟩,
  ⟨5128806,5333941⟩,
  ⟨5126696,5331895⟩,
  ⟨5124597,5329861⟩,
  ⟨5122509,5327837⟩,
  ⟨5120432,5325823⟩,
  ⟨5118365,5323820⟩,
  ⟨5116308,5321828⟩,
  ⟨5114262,5319845⟩,
  ⟨5112226,5317872⟩,
  ⟨5110201,5315910⟩,
  ⟨5108185,5313957⟩,
  ⟨5106180,5312014⟩,
  ⟨5104184,5310081⟩,
  ⟨5102198,5308157⟩,
  ⟨5100222,5306242⟩
]

theorem screenA118500Block00160_00192 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00160 screenA118500Boundary00192 screenA118500Rows00160_00192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 160 screenA118500Rows00160_00192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows00192_00224 : List CellEndpoint := [
  ⟨5098255,5304337⟩,
  ⟨5096297,5302442⟩,
  ⟨5094349,5300555⟩,
  ⟨5092411,5298678⟩,
  ⟨5090481,5296809⟩,
  ⟨5088561,5294949⟩,
  ⟨5086649,5293098⟩,
  ⟨5084747,5291256⟩,
  ⟨5082853,5289423⟩,
  ⟨5080968,5287598⟩,
  ⟨5079092,5285782⟩,
  ⟨5077224,5283973⟩,
  ⟨5075365,5282174⟩,
  ⟨5073514,5280382⟩,
  ⟨5071672,5278599⟩,
  ⟨5069838,5276823⟩,
  ⟨5068012,5275056⟩,
  ⟨5066194,5273297⟩,
  ⟨5064384,5271545⟩,
  ⟨5062582,5269801⟩,
  ⟨5060788,5268065⟩,
  ⟨5059002,5266337⟩,
  ⟨5057223,5264616⟩,
  ⟨5055453,5262903⟩,
  ⟨5053689,5261197⟩,
  ⟨5051934,5259498⟩,
  ⟨5050186,5257807⟩,
  ⟨5048445,5256123⟩,
  ⟨5046711,5254446⟩,
  ⟨5044985,5252776⟩,
  ⟨5043266,5251114⟩,
  ⟨5041554,5249458⟩
]

theorem screenA118500Block00192_00224 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00192 screenA118500Boundary00224 screenA118500Rows00192_00224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 192 screenA118500Rows00192_00224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows00224_00256 : List CellEndpoint := [
  ⟨5039850,5247809⟩,
  ⟨5038152,5246167⟩,
  ⟨5036461,5244532⟩,
  ⟨5034777,5242904⟩,
  ⟨5033101,5241282⟩,
  ⟨5031430,5239667⟩,
  ⟨5029767,5238059⟩,
  ⟨5028110,5236457⟩,
  ⟨5026460,5234861⟩,
  ⟨5024816,5233272⟩,
  ⟨5023179,5231689⟩,
  ⟨5021549,5230113⟩,
  ⟨5019924,5228543⟩,
  ⟨5018306,5226979⟩,
  ⟨5016695,5225421⟩,
  ⟨5015090,5223869⟩,
  ⟨5013490,5222323⟩,
  ⟨5011897,5220784⟩,
  ⟨5010311,5219250⟩,
  ⟨5008730,5217722⟩,
  ⟨5007155,5216200⟩,
  ⟨5005586,5214684⟩,
  ⟨5004023,5213173⟩,
  ⟨5002466,5211669⟩,
  ⟨5000915,5210170⟩,
  ⟨4999369,5208676⟩,
  ⟨4997829,5207189⟩,
  ⟨4996295,5205706⟩,
  ⟨4994767,5204230⟩,
  ⟨4993244,5202758⟩,
  ⟨4991727,5201292⟩,
  ⟨4990215,5199832⟩
]

theorem screenA118500Block00224_00256 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00224 screenA118500Boundary00256 screenA118500Rows00224_00256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 224 screenA118500Rows00224_00256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows00256_00288 : List CellEndpoint := [
  ⟨4988708,5198377⟩,
  ⟨4987208,5196927⟩,
  ⟨4985712,5195482⟩,
  ⟨4984222,5194043⟩,
  ⟨4982737,5192609⟩,
  ⟨4981257,5191179⟩,
  ⟨4979783,5189755⟩,
  ⟨4978314,5188337⟩,
  ⟨4976850,5186923⟩,
  ⟨4975391,5185514⟩,
  ⟨4973937,5184110⟩,
  ⟨4972488,5182711⟩,
  ⟨4971044,5181316⟩,
  ⟨4969606,5179927⟩,
  ⟨4968172,5178543⟩,
  ⟨4966743,5177163⟩,
  ⟨4965319,5175788⟩,
  ⟨4963899,5174417⟩,
  ⟨4962485,5173052⟩,
  ⟨4961075,5171691⟩,
  ⟨4959670,5170334⟩,
  ⟨4958270,5168983⟩,
  ⟨4956874,5167635⟩,
  ⟨4955483,5166293⟩,
  ⟨4954097,5164954⟩,
  ⟨4952715,5163620⟩,
  ⟨4951337,5162291⟩,
  ⟨4949965,5160966⟩,
  ⟨4948596,5159645⟩,
  ⟨4947232,5158329⟩,
  ⟨4945873,5157017⟩,
  ⟨4944518,5155709⟩
]

theorem screenA118500Block00256_00288 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00256 screenA118500Boundary00288 screenA118500Rows00256_00288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 256 screenA118500Rows00256_00288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows00288_00320 : List CellEndpoint := [
  ⟨4943167,5154406⟩,
  ⟨4941820,5153106⟩,
  ⟨4940478,5151811⟩,
  ⟨4939140,5150520⟩,
  ⟨4937807,5149233⟩,
  ⟨4936477,5147950⟩,
  ⟨4935152,5146672⟩,
  ⟨4933831,5145397⟩,
  ⟨4932514,5144126⟩,
  ⟨4931201,5142860⟩,
  ⟨4929892,5141597⟩,
  ⟨4928588,5140338⟩,
  ⟨4927287,5139084⟩,
  ⟨4925990,5137833⟩,
  ⟨4924697,5136586⟩,
  ⟨4923409,5135342⟩,
  ⟨4922124,5134103⟩,
  ⟨4920843,5132867⟩,
  ⟨4919566,5131636⟩,
  ⟨4918292,5130407⟩,
  ⟨4917023,5129183⟩,
  ⟨4915757,5127962⟩,
  ⟨4914495,5126745⟩,
  ⟨4913237,5125532⟩,
  ⟨4911983,5124322⟩,
  ⟨4910732,5123116⟩,
  ⟨4909485,5121914⟩,
  ⟨4908242,5120715⟩,
  ⟨4907002,5119519⟩,
  ⟨4905766,5118327⟩,
  ⟨4904533,5117139⟩,
  ⟨4903304,5115954⟩
]

theorem screenA118500Block00288_00320 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00288 screenA118500Boundary00320 screenA118500Rows00288_00320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 288 screenA118500Rows00288_00320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows00320_00352 : List CellEndpoint := [
  ⟨4902079,5114772⟩,
  ⟨4900857,5113594⟩,
  ⟨4899639,5112420⟩,
  ⟨4898424,5111248⟩,
  ⟨4897212,5110081⟩,
  ⟨4896004,5108916⟩,
  ⟨4894800,5107755⟩,
  ⟨4893599,5106597⟩,
  ⟨4892401,5105442⟩,
  ⟨4891207,5104291⟩,
  ⟨4890016,5103143⟩,
  ⟨4888828,5101998⟩,
  ⟨4887643,5100856⟩,
  ⟨4886462,5099718⟩,
  ⟨4885284,5098583⟩,
  ⟨4884110,5097451⟩,
  ⟨4882938,5096322⟩,
  ⟨4881770,5095196⟩,
  ⟨4880605,5094073⟩,
  ⟨4879443,5092953⟩,
  ⟨4878285,5091837⟩,
  ⟨4877129,5090723⟩,
  ⟨4875977,5089613⟩,
  ⟨4874828,5088505⟩,
  ⟨4873681,5087401⟩,
  ⟨4872538,5086299⟩,
  ⟨4871398,5085201⟩,
  ⟨4870261,5084105⟩,
  ⟨4869127,5083012⟩,
  ⟨4867996,5081923⟩,
  ⟨4866868,5080836⟩,
  ⟨4865743,5079752⟩
]

theorem screenA118500Block00320_00352 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00320 screenA118500Boundary00352 screenA118500Rows00320_00352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 320 screenA118500Rows00320_00352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows00352_00384 : List CellEndpoint := [
  ⟨4864621,5078671⟩,
  ⟨4863501,5077593⟩,
  ⟨4862385,5076517⟩,
  ⟨4861272,5075445⟩,
  ⟨4860161,5074375⟩,
  ⟨4859054,5073308⟩,
  ⟨4857949,5072244⟩,
  ⟨4856847,5071182⟩,
  ⟨4855748,5070124⟩,
  ⟨4854652,5069068⟩,
  ⟨4853558,5068014⟩,
  ⟨4852467,5066964⟩,
  ⟨4851379,5065916⟩,
  ⟨4850294,5064871⟩,
  ⟨4849212,5063828⟩,
  ⟨4848132,5062788⟩,
  ⟨4847055,5061751⟩,
  ⟨4845981,5060717⟩,
  ⟨4844909,5059684⟩,
  ⟨4843840,5058655⟩,
  ⟨4842774,5057628⟩,
  ⟨4841710,5056604⟩,
  ⟨4840649,5055582⟩,
  ⟨4839590,5054563⟩,
  ⟨4838534,5053546⟩,
  ⟨4837481,5052532⟩,
  ⟨4836430,5051520⟩,
  ⟨4835382,5050511⟩,
  ⟨4834337,5049504⟩,
  ⟨4833294,5048500⟩,
  ⟨4832253,5047498⟩,
  ⟨4831215,5046499⟩
]

theorem screenA118500Block00352_00384 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00352 screenA118500Boundary00384 screenA118500Rows00352_00384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 352 screenA118500Rows00352_00384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows00384_00416 : List CellEndpoint := [
  ⟨4830179,5045502⟩,
  ⟨4829146,5044507⟩,
  ⟨4828116,5043515⟩,
  ⟨4827088,5042526⟩,
  ⟨4826062,5041538⟩,
  ⟨4825038,5040553⟩,
  ⟨4824018,5039570⟩,
  ⟨4822999,5038590⟩,
  ⟨4821983,5037612⟩,
  ⟨4820969,5036636⟩,
  ⟨4819958,5035663⟩,
  ⟨4818949,5034692⟩,
  ⟨4817943,5033723⟩,
  ⟨4816938,5032756⟩,
  ⟨4815936,5031792⟩,
  ⟨4814937,5030830⟩,
  ⟨4813939,5029870⟩,
  ⟨4812944,5028913⟩,
  ⟨4811952,5027957⟩,
  ⟨4810961,5027004⟩,
  ⟨4809973,5026053⟩,
  ⟨4808987,5025104⟩,
  ⟨4808003,5024158⟩,
  ⟨4807022,5023213⟩,
  ⟨4806043,5022271⟩,
  ⟨4805065,5021331⟩,
  ⟨4804091,5020393⟩,
  ⟨4803118,5019457⟩,
  ⟨4802147,5018523⟩,
  ⟨4801179,5017591⟩,
  ⟨4800213,5016662⟩,
  ⟨4799249,5015734⟩
]

theorem screenA118500Block00384_00416 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00384 screenA118500Boundary00416 screenA118500Rows00384_00416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 384 screenA118500Rows00384_00416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows00416_00448 : List CellEndpoint := [
  ⟨4798287,5014809⟩,
  ⟨4797327,5013886⟩,
  ⟨4796369,5012964⟩,
  ⟨4795414,5012045⟩,
  ⟨4794460,5011128⟩,
  ⟨4793509,5010212⟩,
  ⟨4792560,5009299⟩,
  ⟨4791613,5008388⟩,
  ⟨4790667,5007479⟩,
  ⟨4789724,5006572⟩,
  ⟨4788783,5005666⟩,
  ⟨4787844,5004763⟩,
  ⟨4786907,5003862⟩,
  ⟨4785972,5002962⟩,
  ⟨4785039,5002065⟩,
  ⟨4784108,5001170⟩,
  ⟨4783179,5000276⟩,
  ⟨4782252,4999384⟩,
  ⟨4781327,4998495⟩,
  ⟨4780404,4997607⟩,
  ⟨4779482,4996721⟩,
  ⟨4778563,4995837⟩,
  ⟨4777646,4994955⟩,
  ⟨4776731,4994074⟩,
  ⟨4775817,4993196⟩,
  ⟨4774905,4992319⟩,
  ⟨4773996,4991445⟩,
  ⟨4773088,4990572⟩,
  ⟨4772182,4989701⟩,
  ⟨4771278,4988831⟩,
  ⟨4770376,4987964⟩,
  ⟨4769476,4987098⟩
]

theorem screenA118500Block00416_00448 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00416 screenA118500Boundary00448 screenA118500Rows00416_00448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 416 screenA118500Rows00416_00448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows00448_00480 : List CellEndpoint := [
  ⟨4768577,4986234⟩,
  ⟨4767681,4985372⟩,
  ⟨4766786,4984512⟩,
  ⟨4765893,4983654⟩,
  ⟨4765002,4982797⟩,
  ⟨4764113,4981942⟩,
  ⟨4763225,4981089⟩,
  ⟨4762339,4980237⟩,
  ⟨4761455,4979387⟩,
  ⟨4760573,4978539⟩,
  ⟨4759693,4977693⟩,
  ⟨4758814,4976848⟩,
  ⟨4757937,4976005⟩,
  ⟨4757062,4975164⟩,
  ⟨4756189,4974325⟩,
  ⟨4755317,4973487⟩,
  ⟨4754448,4972651⟩,
  ⟨4753579,4971816⟩,
  ⟨4752713,4970983⟩,
  ⟨4751848,4970152⟩,
  ⟨4750985,4969323⟩,
  ⟨4750124,4968495⟩,
  ⟨4749264,4967668⟩,
  ⟨4748406,4966844⟩,
  ⟨4747550,4966021⟩,
  ⟨4746695,4965199⟩,
  ⟨4745842,4964380⟩,
  ⟨4744991,4963561⟩,
  ⟨4744141,4962745⟩,
  ⟨4743293,4961930⟩,
  ⟨4742447,4961116⟩,
  ⟨4741602,4960305⟩
]

theorem screenA118500Block00448_00480 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00448 screenA118500Boundary00480 screenA118500Rows00448_00480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 448 screenA118500Rows00448_00480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows00480_00512 : List CellEndpoint := [
  ⟨4740759,4959494⟩,
  ⟨4739917,4958686⟩,
  ⟨4739077,4957879⟩,
  ⟨4738239,4957073⟩,
  ⟨4737402,4956269⟩,
  ⟨4736567,4955466⟩,
  ⟨4735733,4954665⟩,
  ⟨4734901,4953866⟩,
  ⟨4734071,4953068⟩,
  ⟨4733242,4952272⟩,
  ⟨4732415,4951477⟩,
  ⟨4731589,4950683⟩,
  ⟨4730765,4949891⟩,
  ⟨4729942,4949101⟩,
  ⟨4729121,4948312⟩,
  ⟨4728301,4947525⟩,
  ⟨4727483,4946739⟩,
  ⟨4726666,4945954⟩,
  ⟨4725851,4945171⟩,
  ⟨4725038,4944389⟩,
  ⟨4724226,4943609⟩,
  ⟨4723415,4942831⟩,
  ⟨4722606,4942053⟩,
  ⟨4721798,4941277⟩,
  ⟨4720992,4940503⟩,
  ⟨4720187,4939730⟩,
  ⟨4719384,4938958⟩,
  ⟨4718582,4938188⟩,
  ⟨4717782,4937420⟩,
  ⟨4716983,4936652⟩,
  ⟨4716186,4935886⟩,
  ⟨4715390,4935122⟩
]

theorem screenA118500Block00480_00512 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00480 screenA118500Boundary00512 screenA118500Rows00480_00512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 480 screenA118500Rows00480_00512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows00000_00064 : List CellEndpoint := screenA118500Rows00000_00032++screenA118500Rows00032_00064
theorem screenA118500Block00000_00064 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00000 screenA118500Boundary00064 screenA118500Rows00000_00064 :=
  screenA118500Block00000_00032.append screenA118500Block00032_00064

def screenA118500Rows00064_00128 : List CellEndpoint := screenA118500Rows00064_00096++screenA118500Rows00096_00128
theorem screenA118500Block00064_00128 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00064 screenA118500Boundary00128 screenA118500Rows00064_00128 :=
  screenA118500Block00064_00096.append screenA118500Block00096_00128

def screenA118500Rows00000_00128 : List CellEndpoint := screenA118500Rows00000_00064++screenA118500Rows00064_00128
theorem screenA118500Block00000_00128 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00000 screenA118500Boundary00128 screenA118500Rows00000_00128 :=
  screenA118500Block00000_00064.append screenA118500Block00064_00128

def screenA118500Rows00128_00192 : List CellEndpoint := screenA118500Rows00128_00160++screenA118500Rows00160_00192
theorem screenA118500Block00128_00192 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00128 screenA118500Boundary00192 screenA118500Rows00128_00192 :=
  screenA118500Block00128_00160.append screenA118500Block00160_00192

def screenA118500Rows00192_00256 : List CellEndpoint := screenA118500Rows00192_00224++screenA118500Rows00224_00256
theorem screenA118500Block00192_00256 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00192 screenA118500Boundary00256 screenA118500Rows00192_00256 :=
  screenA118500Block00192_00224.append screenA118500Block00224_00256

def screenA118500Rows00128_00256 : List CellEndpoint := screenA118500Rows00128_00192++screenA118500Rows00192_00256
theorem screenA118500Block00128_00256 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00128 screenA118500Boundary00256 screenA118500Rows00128_00256 :=
  screenA118500Block00128_00192.append screenA118500Block00192_00256

def screenA118500Rows00000_00256 : List CellEndpoint := screenA118500Rows00000_00128++screenA118500Rows00128_00256
theorem screenA118500Block00000_00256 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00000 screenA118500Boundary00256 screenA118500Rows00000_00256 :=
  screenA118500Block00000_00128.append screenA118500Block00128_00256

def screenA118500Rows00256_00320 : List CellEndpoint := screenA118500Rows00256_00288++screenA118500Rows00288_00320
theorem screenA118500Block00256_00320 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00256 screenA118500Boundary00320 screenA118500Rows00256_00320 :=
  screenA118500Block00256_00288.append screenA118500Block00288_00320

def screenA118500Rows00320_00384 : List CellEndpoint := screenA118500Rows00320_00352++screenA118500Rows00352_00384
theorem screenA118500Block00320_00384 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00320 screenA118500Boundary00384 screenA118500Rows00320_00384 :=
  screenA118500Block00320_00352.append screenA118500Block00352_00384

def screenA118500Rows00256_00384 : List CellEndpoint := screenA118500Rows00256_00320++screenA118500Rows00320_00384
theorem screenA118500Block00256_00384 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00256 screenA118500Boundary00384 screenA118500Rows00256_00384 :=
  screenA118500Block00256_00320.append screenA118500Block00320_00384

def screenA118500Rows00384_00448 : List CellEndpoint := screenA118500Rows00384_00416++screenA118500Rows00416_00448
theorem screenA118500Block00384_00448 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00384 screenA118500Boundary00448 screenA118500Rows00384_00448 :=
  screenA118500Block00384_00416.append screenA118500Block00416_00448

def screenA118500Rows00448_00512 : List CellEndpoint := screenA118500Rows00448_00480++screenA118500Rows00480_00512
theorem screenA118500Block00448_00512 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00448 screenA118500Boundary00512 screenA118500Rows00448_00512 :=
  screenA118500Block00448_00480.append screenA118500Block00480_00512

def screenA118500Rows00384_00512 : List CellEndpoint := screenA118500Rows00384_00448++screenA118500Rows00448_00512
theorem screenA118500Block00384_00512 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00384 screenA118500Boundary00512 screenA118500Rows00384_00512 :=
  screenA118500Block00384_00448.append screenA118500Block00448_00512

def screenA118500Rows00256_00512 : List CellEndpoint := screenA118500Rows00256_00384++screenA118500Rows00384_00512
theorem screenA118500Block00256_00512 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00256 screenA118500Boundary00512 screenA118500Rows00256_00512 :=
  screenA118500Block00256_00384.append screenA118500Block00384_00512

def screenA118500Rows00000_00512 : List CellEndpoint := screenA118500Rows00000_00256++screenA118500Rows00256_00512
theorem screenA118500Block00000_00512 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00000 screenA118500Boundary00512 screenA118500Rows00000_00512 :=
  screenA118500Block00000_00256.append screenA118500Block00256_00512

end V8.RealModel.ScreenGrid
