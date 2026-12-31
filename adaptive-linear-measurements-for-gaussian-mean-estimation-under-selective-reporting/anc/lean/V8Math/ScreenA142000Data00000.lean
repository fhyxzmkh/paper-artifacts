import V8Math.ScreenA142000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA142000Rows00000_00032 : List CellEndpoint := [
  ⟨6846483,8000000⟩,
  ⟨6645226,7002027⟩,
  ⟨6524741,6805192⟩,
  ⟨6437947,6687473⟩,
  ⟨6369845,6602729⟩,
  ⟨6313681,6536271⟩,
  ⟨6265819,6481487⟩,
  ⟨6224076,6434820⟩,
  ⟨6187033,6394131⟩,
  ⟨6153717,6358034⟩,
  ⟨6123430,6325578⟩,
  ⟨6095655,6296080⟩,
  ⟨6069998,6269035⟩,
  ⟨6046150,6244057⟩,
  ⟨6023868,6220846⟩,
  ⟨6002953,6199163⟩,
  ⟨5983243,6178813⟩,
  ⟨5964604,6159640⟩,
  ⟨5946921,6141510⟩,
  ⟨5930100,6124314⟩,
  ⟨5914057,6107957⟩,
  ⟨5898722,6092360⟩,
  ⟨5884033,6077453⟩,
  ⟨5869937,6063176⟩,
  ⟨5856386,6049477⟩,
  ⟨5843339,6036309⟩,
  ⟨5830758,6023633⟩,
  ⟨5818610,6011410⟩,
  ⟨5806865,5999610⟩,
  ⟨5795498,5988203⟩,
  ⟨5784483,5977163⟩,
  ⟨5773798,5966466⟩
]

theorem screenA142000Block00000_00032 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00000 screenA142000Boundary00032 screenA142000Rows00000_00032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 0 screenA142000Rows00000_00032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows00032_00064 : List CellEndpoint := [
  ⟨5763425,5956092⟩,
  ⟨5753345,5946021⟩,
  ⟨5743540,5936234⟩,
  ⟨5733997,5926717⟩,
  ⟨5724701,5917454⟩,
  ⟨5715638,5908432⟩,
  ⟨5706799,5899637⟩,
  ⟨5698170,5891060⟩,
  ⟨5689743,5882687⟩,
  ⟨5681507,5874511⟩,
  ⟨5673454,5866521⟩,
  ⟨5665576,5858710⟩,
  ⟨5657865,5851068⟩,
  ⟨5650314,5843589⟩,
  ⟨5642916,5836266⟩,
  ⟨5635665,5829091⟩,
  ⟨5628555,5822060⟩,
  ⟨5621580,5815166⟩,
  ⟨5614735,5808403⟩,
  ⟨5608016,5801767⟩,
  ⟨5601417,5795253⟩,
  ⟨5594935,5788857⟩,
  ⟨5588564,5782573⟩,
  ⟨5582302,5776398⟩,
  ⟨5576144,5770329⟩,
  ⟨5570086,5764361⟩,
  ⟨5564127,5758491⟩,
  ⟨5558261,5752716⟩,
  ⟨5552487,5747033⟩,
  ⟨5546801,5741438⟩,
  ⟨5541201,5735930⟩,
  ⟨5535684,5730504⟩
]

theorem screenA142000Block00032_00064 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00032 screenA142000Boundary00064 screenA142000Rows00032_00064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 32 screenA142000Rows00032_00064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows00064_00096 : List CellEndpoint := [
  ⟨5530247,5725160⟩,
  ⟨5524888,5719893⟩,
  ⟨5519605,5714703⟩,
  ⟨5514396,5709586⟩,
  ⟨5509258,5704541⟩,
  ⟨5504190,5699565⟩,
  ⟨5499189,5694657⟩,
  ⟨5494254,5689814⟩,
  ⟨5489383,5685036⟩,
  ⟨5484575,5680320⟩,
  ⟨5479827,5675664⟩,
  ⟨5475138,5671067⟩,
  ⟨5470506,5666527⟩,
  ⟨5465931,5662044⟩,
  ⟨5461411,5657615⟩,
  ⟨5456943,5653239⟩,
  ⟨5452528,5648916⟩,
  ⟨5448164,5644642⟩,
  ⟨5443850,5640419⟩,
  ⟨5439584,5636243⟩,
  ⟨5435365,5632115⟩,
  ⟨5431193,5628032⟩,
  ⟨5427066,5623995⟩,
  ⟨5422983,5620002⟩,
  ⟨5418944,5616052⟩,
  ⟨5414947,5612143⟩,
  ⟨5410991,5608276⟩,
  ⟨5407076,5604449⟩,
  ⟨5403201,5600662⟩,
  ⟨5399364,5596913⟩,
  ⟨5395566,5593202⟩,
  ⟨5391804,5589528⟩
]

theorem screenA142000Block00064_00096 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00064 screenA142000Boundary00096 screenA142000Rows00064_00096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 64 screenA142000Rows00064_00096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows00096_00128 : List CellEndpoint := [
  ⟨5388080,5585890⟩,
  ⟨5384391,5582287⟩,
  ⟨5380737,5578719⟩,
  ⟨5377118,5575186⟩,
  ⟨5373532,5571686⟩,
  ⟨5369980,5568218⟩,
  ⟨5366460,5564783⟩,
  ⟨5362972,5561380⟩,
  ⟨5359515,5558007⟩,
  ⟨5356089,5554664⟩,
  ⟨5352693,5551352⟩,
  ⟨5349327,5548069⟩,
  ⟨5345990,5544814⟩,
  ⟨5342681,5541588⟩,
  ⟨5339400,5538389⟩,
  ⟨5336147,5535218⟩,
  ⟨5332921,5532073⟩,
  ⟨5329721,5528955⟩,
  ⟨5326548,5525862⟩,
  ⟨5323400,5522795⟩,
  ⟨5320278,5519753⟩,
  ⟨5317181,5516735⟩,
  ⟨5314108,5513742⟩,
  ⟨5311059,5510772⟩,
  ⟨5308034,5507826⟩,
  ⟨5305032,5504903⟩,
  ⟨5302053,5502002⟩,
  ⟨5299096,5499123⟩,
  ⟨5296162,5496267⟩,
  ⟨5293250,5493432⟩,
  ⟨5290359,5490618⟩,
  ⟨5287489,5487825⟩
]

theorem screenA142000Block00096_00128 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00096 screenA142000Boundary00128 screenA142000Rows00096_00128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 96 screenA142000Rows00096_00128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows00128_00160 : List CellEndpoint := [
  ⟨5284641,5485053⟩,
  ⟨5281813,5482301⟩,
  ⟨5279005,5479569⟩,
  ⟨5276217,5476856⟩,
  ⟨5273449,5474163⟩,
  ⟨5270700,5471489⟩,
  ⟨5267970,5468834⟩,
  ⟨5265259,5466198⟩,
  ⟨5262567,5463579⟩,
  ⟨5259893,5460979⟩,
  ⟨5257237,5458396⟩,
  ⟨5254599,5455831⟩,
  ⟨5251978,5453284⟩,
  ⟨5249375,5450753⟩,
  ⟨5246788,5448239⟩,
  ⟨5244219,5445741⟩,
  ⟨5241666,5443260⟩,
  ⟨5239130,5440795⟩,
  ⟨5236610,5438346⟩,
  ⟨5234105,5435913⟩,
  ⟨5231617,5433495⟩,
  ⟨5229144,5431093⟩,
  ⟨5226686,5428705⟩,
  ⟨5224244,5426332⟩,
  ⟨5221816,5423974⟩,
  ⟨5219403,5421631⟩,
  ⟨5217005,5419302⟩,
  ⟨5214621,5416987⟩,
  ⟨5212252,5414686⟩,
  ⟨5209896,5412399⟩,
  ⟨5207554,5410125⟩,
  ⟨5205227,5407865⟩
]

theorem screenA142000Block00128_00160 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00128 screenA142000Boundary00160 screenA142000Rows00128_00160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 128 screenA142000Rows00128_00160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows00160_00192 : List CellEndpoint := [
  ⟨5202912,5405618⟩,
  ⟨5200611,5403384⟩,
  ⟨5198323,5401164⟩,
  ⟨5196048,5398956⟩,
  ⟨5193787,5396760⟩,
  ⟨5191538,5394578⟩,
  ⟨5189301,5392407⟩,
  ⟨5187077,5390249⟩,
  ⟨5184865,5388103⟩,
  ⟨5182666,5385969⟩,
  ⟨5180478,5383846⟩,
  ⟨5178302,5381736⟩,
  ⟨5176139,5379637⟩,
  ⟨5173986,5377549⟩,
  ⟨5171846,5375472⟩,
  ⟨5169716,5373407⟩,
  ⟨5167598,5371353⟩,
  ⟨5165491,5369309⟩,
  ⟨5163395,5367277⟩,
  ⟨5161310,5365255⟩,
  ⟨5159236,5363243⟩,
  ⟨5157172,5361242⟩,
  ⟨5155119,5359252⟩,
  ⟨5153076,5357271⟩,
  ⟨5151044,5355301⟩,
  ⟨5149022,5353341⟩,
  ⟨5147010,5351390⟩,
  ⟨5145008,5349450⟩,
  ⟨5143015,5347519⟩,
  ⟨5141033,5345598⟩,
  ⟨5139060,5343686⟩,
  ⟨5137097,5341783⟩
]

theorem screenA142000Block00160_00192 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00160 screenA142000Boundary00192 screenA142000Rows00160_00192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 160 screenA142000Rows00160_00192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows00192_00224 : List CellEndpoint := [
  ⟨5135144,5339890⟩,
  ⟨5133200,5338006⟩,
  ⟨5131265,5336132⟩,
  ⟨5129339,5334266⟩,
  ⟨5127423,5332409⟩,
  ⟨5125515,5330561⟩,
  ⟨5123617,5328722⟩,
  ⟨5121727,5326891⟩,
  ⟨5119846,5325069⟩,
  ⟨5117974,5323256⟩,
  ⟨5116110,5321451⟩,
  ⟨5114255,5319654⟩,
  ⟨5112409,5317866⟩,
  ⟨5110570,5316086⟩,
  ⟨5108740,5314313⟩,
  ⟨5106919,5312549⟩,
  ⟨5105105,5310793⟩,
  ⟨5103300,5309045⟩,
  ⟨5101502,5307304⟩,
  ⟨5099712,5305572⟩,
  ⟨5097931,5303847⟩,
  ⟨5096157,5302129⟩,
  ⟨5094390,5300419⟩,
  ⟨5092631,5298717⟩,
  ⟨5090880,5297022⟩,
  ⟨5089137,5295334⟩,
  ⟨5087400,5293653⟩,
  ⟨5085672,5291980⟩,
  ⟨5083950,5290314⟩,
  ⟨5082236,5288655⟩,
  ⟨5080528,5287003⟩,
  ⟨5078828,5285358⟩
]

theorem screenA142000Block00192_00224 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00192 screenA142000Boundary00224 screenA142000Rows00192_00224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 192 screenA142000Rows00192_00224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows00224_00256 : List CellEndpoint := [
  ⟨5077135,5283719⟩,
  ⟨5075449,5282088⟩,
  ⟨5073770,5280463⟩,
  ⟨5072098,5278845⟩,
  ⟨5070432,5277234⟩,
  ⟨5068774,5275629⟩,
  ⟨5067122,5274031⟩,
  ⟨5065476,5272439⟩,
  ⟨5063838,5270854⟩,
  ⟨5062205,5269275⟩,
  ⟨5060579,5267702⟩,
  ⟨5058960,5266136⟩,
  ⟨5057347,5264576⟩,
  ⟨5055740,5263022⟩,
  ⟨5054140,5261474⟩,
  ⟨5052546,5259932⟩,
  ⟨5050958,5258397⟩,
  ⟨5049376,5256867⟩,
  ⟨5047800,5255343⟩,
  ⟨5046230,5253825⟩,
  ⟨5044666,5252313⟩,
  ⟨5043108,5250806⟩,
  ⟨5041556,5249306⟩,
  ⟨5040010,5247811⟩,
  ⟨5038469,5246321⟩,
  ⟨5036934,5244838⟩,
  ⟨5035405,5243359⟩,
  ⟨5033882,5241887⟩,
  ⟨5032364,5240420⟩,
  ⟨5030852,5238958⟩,
  ⟨5029345,5237501⟩,
  ⟨5027844,5236050⟩
]

theorem screenA142000Block00224_00256 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00224 screenA142000Boundary00256 screenA142000Rows00224_00256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 224 screenA142000Rows00224_00256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows00256_00288 : List CellEndpoint := [
  ⟨5026348,5234605⟩,
  ⟨5024858,5233164⟩,
  ⟨5023373,5231729⟩,
  ⟨5021893,5230299⟩,
  ⟨5020418,5228874⟩,
  ⟨5018949,5227454⟩,
  ⟨5017485,5226039⟩,
  ⟨5016026,5224630⟩,
  ⟨5014572,5223225⟩,
  ⟨5013124,5221825⟩,
  ⟨5011680,5220430⟩,
  ⟨5010241,5219041⟩,
  ⟨5008808,5217655⟩,
  ⟨5007379,5216275⟩,
  ⟨5005955,5214900⟩,
  ⟨5004536,5213529⟩,
  ⟨5003122,5212163⟩,
  ⟨5001713,5210802⟩,
  ⟨5000308,5209445⟩,
  ⟨4998909,5208093⟩,
  ⟨4997514,5206745⟩,
  ⟨4996123,5205402⟩,
  ⟨4994737,5204064⟩,
  ⟨4993356,5202730⟩,
  ⟨4991979,5201400⟩,
  ⟨4990607,5200075⟩,
  ⟨4989240,5198755⟩,
  ⟨4987877,5197438⟩,
  ⟨4986518,5196126⟩,
  ⟨4985164,5194819⟩,
  ⟨4983814,5193515⟩,
  ⟨4982468,5192216⟩
]

theorem screenA142000Block00256_00288 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00256 screenA142000Boundary00288 screenA142000Rows00256_00288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 256 screenA142000Rows00256_00288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows00288_00320 : List CellEndpoint := [
  ⟨4981127,5190921⟩,
  ⟨4979790,5189630⟩,
  ⟨4978458,5188344⟩,
  ⟨4977129,5187061⟩,
  ⟨4975805,5185783⟩,
  ⟨4974485,5184508⟩,
  ⟨4973169,5183238⟩,
  ⟨4971858,5181972⟩,
  ⟨4970550,5180710⟩,
  ⟨4969247,5179451⟩,
  ⟨4967947,5178197⟩,
  ⟨4966652,5176947⟩,
  ⟨4965360,5175700⟩,
  ⟨4964073,5174458⟩,
  ⟨4962789,5173219⟩,
  ⟨4961510,5171984⟩,
  ⟨4960234,5170753⟩,
  ⟨4958962,5169525⟩,
  ⟨4957694,5168302⟩,
  ⟨4956430,5167082⟩,
  ⟨4955170,5165865⟩,
  ⟨4953913,5164653⟩,
  ⟨4952660,5163444⟩,
  ⟨4951411,5162239⟩,
  ⟨4950166,5161037⟩,
  ⟨4948924,5159839⟩,
  ⟨4947686,5158644⟩,
  ⟨4946452,5157453⟩,
  ⟨4945221,5156266⟩,
  ⟨4943994,5155082⟩,
  ⟨4942770,5153901⟩,
  ⟨4941550,5152724⟩
]

theorem screenA142000Block00288_00320 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00288 screenA142000Boundary00320 screenA142000Rows00288_00320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 288 screenA142000Rows00288_00320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows00320_00352 : List CellEndpoint := [
  ⟨4940333,5151551⟩,
  ⟨4939120,5150381⟩,
  ⟨4937911,5149214⟩,
  ⟨4936705,5148050⟩,
  ⟨4935502,5146890⟩,
  ⟨4934303,5145734⟩,
  ⟨4933107,5144580⟩,
  ⟨4931914,5143430⟩,
  ⟨4930725,5142283⟩,
  ⟨4929539,5141139⟩,
  ⟨4928357,5139999⟩,
  ⟨4927178,5138862⟩,
  ⟨4926002,5137728⟩,
  ⟨4924830,5136597⟩,
  ⟨4923660,5135469⟩,
  ⟨4922494,5134345⟩,
  ⟨4921331,5133224⟩,
  ⟨4920172,5132105⟩,
  ⟨4919015,5130990⟩,
  ⟨4917862,5129878⟩,
  ⟨4916711,5128769⟩,
  ⟨4915564,5127663⟩,
  ⟨4914420,5126560⟩,
  ⟨4913279,5125460⟩,
  ⟨4912141,5124363⟩,
  ⟨4911007,5123269⟩,
  ⟨4909875,5122178⟩,
  ⟨4908746,5121089⟩,
  ⟨4907620,5120004⟩,
  ⟨4906498,5118922⟩,
  ⟨4905378,5117842⟩,
  ⟨4904261,5116766⟩
]

theorem screenA142000Block00320_00352 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00320 screenA142000Boundary00352 screenA142000Rows00320_00352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 320 screenA142000Rows00320_00352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows00352_00384 : List CellEndpoint := [
  ⟨4903147,5115692⟩,
  ⟨4902036,5114621⟩,
  ⟨4900928,5113553⟩,
  ⟨4899822,5112488⟩,
  ⟨4898720,5111425⟩,
  ⟨4897621,5110365⟩,
  ⟨4896524,5109308⟩,
  ⟨4895430,5108254⟩,
  ⟨4894339,5107203⟩,
  ⟨4893251,5106154⟩,
  ⟨4892165,5105108⟩,
  ⟨4891083,5104064⟩,
  ⟨4890003,5103024⟩,
  ⟨4888925,5101985⟩,
  ⟨4887851,5100950⟩,
  ⟨4886779,5099917⟩,
  ⟨4885710,5098887⟩,
  ⟨4884644,5097859⟩,
  ⟨4883580,5096834⟩,
  ⟨4882519,5095812⟩,
  ⟨4881460,5094792⟩,
  ⟨4880404,5093775⟩,
  ⟨4879351,5092760⟩,
  ⟨4878300,5091748⟩,
  ⟨4877252,5090738⟩,
  ⟨4876207,5089731⟩,
  ⟨4875164,5088726⟩,
  ⟨4874123,5087724⟩,
  ⟨4873085,5086724⟩,
  ⟨4872050,5085727⟩,
  ⟨4871017,5084732⟩,
  ⟨4869987,5083739⟩
]

theorem screenA142000Block00352_00384 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00352 screenA142000Boundary00384 screenA142000Rows00352_00384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 352 screenA142000Rows00352_00384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows00384_00416 : List CellEndpoint := [
  ⟨4868959,5082749⟩,
  ⟨4867933,5081761⟩,
  ⟨4866910,5080776⟩,
  ⟨4865890,5079793⟩,
  ⟨4864872,5078812⟩,
  ⟨4863856,5077834⟩,
  ⟨4862843,5076858⟩,
  ⟨4861832,5075884⟩,
  ⟨4860823,5074913⟩,
  ⟨4859817,5073944⟩,
  ⟨4858813,5072977⟩,
  ⟨4857812,5072013⟩,
  ⟨4856813,5071051⟩,
  ⟨4855816,5070091⟩,
  ⟨4854822,5069133⟩,
  ⟨4853829,5068178⟩,
  ⟨4852839,5067224⟩,
  ⟨4851852,5066273⟩,
  ⟨4850867,5065325⟩,
  ⟨4849883,5064378⟩,
  ⟨4848903,5063434⟩,
  ⟨4847924,5062491⟩,
  ⟨4846948,5061551⟩,
  ⟨4845973,5060613⟩,
  ⟨4845001,5059678⟩,
  ⟨4844032,5058744⟩,
  ⟨4843064,5057812⟩,
  ⟨4842099,5056883⟩,
  ⟨4841135,5055956⟩,
  ⟨4840174,5055030⟩,
  ⟨4839215,5054107⟩,
  ⟨4838259,5053186⟩
]

theorem screenA142000Block00384_00416 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00384 screenA142000Boundary00416 screenA142000Rows00384_00416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 384 screenA142000Rows00384_00416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows00416_00448 : List CellEndpoint := [
  ⟨4837304,5052267⟩,
  ⟨4836351,5051350⟩,
  ⟨4835401,5050435⟩,
  ⟨4834452,5049522⟩,
  ⟨4833506,5048611⟩,
  ⟨4832562,5047702⟩,
  ⟨4831620,5046796⟩,
  ⟨4830679,5045891⟩,
  ⟨4829741,5044988⟩,
  ⟨4828805,5044087⟩,
  ⟨4827871,5043188⟩,
  ⟨4826939,5042291⟩,
  ⟨4826009,5041396⟩,
  ⟨4825081,5040503⟩,
  ⟨4824155,5039612⟩,
  ⟨4823231,5038722⟩,
  ⟨4822309,5037835⟩,
  ⟨4821389,5036950⟩,
  ⟨4820471,5036066⟩,
  ⟨4819555,5035184⟩,
  ⟨4818641,5034305⟩,
  ⟨4817728,5033427⟩,
  ⟨4816818,5032551⟩,
  ⟨4815909,5031677⟩,
  ⟨4815003,5030804⟩,
  ⟨4814098,5029934⟩,
  ⟨4813195,5029065⟩,
  ⟨4812295,5028198⟩,
  ⟨4811395,5027333⟩,
  ⟨4810498,5026470⟩,
  ⟨4809603,5025609⟩,
  ⟨4808710,5024749⟩
]

theorem screenA142000Block00416_00448 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00416 screenA142000Boundary00448 screenA142000Rows00416_00448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 416 screenA142000Rows00416_00448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows00448_00480 : List CellEndpoint := [
  ⟨4807818,5023891⟩,
  ⟨4806928,5023035⟩,
  ⟨4806040,5022181⟩,
  ⟨4805154,5021329⟩,
  ⟨4804270,5020478⟩,
  ⟨4803387,5019629⟩,
  ⟨4802506,5018781⟩,
  ⟨4801627,5017936⟩,
  ⟨4800750,5017092⟩,
  ⟨4799875,5016250⟩,
  ⟨4799001,5015410⟩,
  ⟨4798129,5014571⟩,
  ⟨4797259,5013734⟩,
  ⟨4796390,5012899⟩,
  ⟨4795524,5012065⟩,
  ⟨4794659,5011233⟩,
  ⟨4793795,5010403⟩,
  ⟨4792934,5009574⟩,
  ⟨4792074,5008747⟩,
  ⟨4791216,5007922⟩,
  ⟨4790359,5007098⟩,
  ⟨4789505,5006276⟩,
  ⟨4788651,5005456⟩,
  ⟨4787800,5004637⟩,
  ⟨4786950,5003820⟩,
  ⟨4786102,5003004⟩,
  ⟨4785256,5002190⟩,
  ⟨4784411,5001378⟩,
  ⟨4783568,5000567⟩,
  ⟨4782726,4999757⟩,
  ⟨4781886,4998950⟩,
  ⟨4781048,4998144⟩
]

theorem screenA142000Block00448_00480 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00448 screenA142000Boundary00480 screenA142000Rows00448_00480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 448 screenA142000Rows00448_00480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows00480_00512 : List CellEndpoint := [
  ⟨4780211,4997339⟩,
  ⟨4779376,4996536⟩,
  ⟨4778542,4995735⟩,
  ⟨4777710,4994935⟩,
  ⟨4776880,4994136⟩,
  ⟨4776051,4993340⟩,
  ⟨4775224,4992544⟩,
  ⟨4774399,4991750⟩,
  ⟨4773574,4990958⟩,
  ⟨4772752,4990167⟩,
  ⟨4771931,4989378⟩,
  ⟨4771111,4988590⟩,
  ⟨4770294,4987804⟩,
  ⟨4769477,4987019⟩,
  ⟨4768662,4986236⟩,
  ⟨4767849,4985454⟩,
  ⟨4767037,4984674⟩,
  ⟨4766227,4983895⟩,
  ⟨4765418,4983117⟩,
  ⟨4764611,4982341⟩,
  ⟨4763805,4981566⟩,
  ⟨4763000,4980793⟩,
  ⟨4762198,4980022⟩,
  ⟨4761396,4979251⟩,
  ⟨4760596,4978482⟩,
  ⟨4759798,4977715⟩,
  ⟨4759001,4976949⟩,
  ⟨4758205,4976184⟩,
  ⟨4757411,4975421⟩,
  ⟨4756618,4974659⟩,
  ⟨4755827,4973898⟩,
  ⟨4755037,4973139⟩
]

theorem screenA142000Block00480_00512 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00480 screenA142000Boundary00512 screenA142000Rows00480_00512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 480 screenA142000Rows00480_00512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows00000_00064 : List CellEndpoint := screenA142000Rows00000_00032++screenA142000Rows00032_00064
theorem screenA142000Block00000_00064 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00000 screenA142000Boundary00064 screenA142000Rows00000_00064 :=
  screenA142000Block00000_00032.append screenA142000Block00032_00064

def screenA142000Rows00064_00128 : List CellEndpoint := screenA142000Rows00064_00096++screenA142000Rows00096_00128
theorem screenA142000Block00064_00128 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00064 screenA142000Boundary00128 screenA142000Rows00064_00128 :=
  screenA142000Block00064_00096.append screenA142000Block00096_00128

def screenA142000Rows00000_00128 : List CellEndpoint := screenA142000Rows00000_00064++screenA142000Rows00064_00128
theorem screenA142000Block00000_00128 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00000 screenA142000Boundary00128 screenA142000Rows00000_00128 :=
  screenA142000Block00000_00064.append screenA142000Block00064_00128

def screenA142000Rows00128_00192 : List CellEndpoint := screenA142000Rows00128_00160++screenA142000Rows00160_00192
theorem screenA142000Block00128_00192 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00128 screenA142000Boundary00192 screenA142000Rows00128_00192 :=
  screenA142000Block00128_00160.append screenA142000Block00160_00192

def screenA142000Rows00192_00256 : List CellEndpoint := screenA142000Rows00192_00224++screenA142000Rows00224_00256
theorem screenA142000Block00192_00256 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00192 screenA142000Boundary00256 screenA142000Rows00192_00256 :=
  screenA142000Block00192_00224.append screenA142000Block00224_00256

def screenA142000Rows00128_00256 : List CellEndpoint := screenA142000Rows00128_00192++screenA142000Rows00192_00256
theorem screenA142000Block00128_00256 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00128 screenA142000Boundary00256 screenA142000Rows00128_00256 :=
  screenA142000Block00128_00192.append screenA142000Block00192_00256

def screenA142000Rows00000_00256 : List CellEndpoint := screenA142000Rows00000_00128++screenA142000Rows00128_00256
theorem screenA142000Block00000_00256 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00000 screenA142000Boundary00256 screenA142000Rows00000_00256 :=
  screenA142000Block00000_00128.append screenA142000Block00128_00256

def screenA142000Rows00256_00320 : List CellEndpoint := screenA142000Rows00256_00288++screenA142000Rows00288_00320
theorem screenA142000Block00256_00320 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00256 screenA142000Boundary00320 screenA142000Rows00256_00320 :=
  screenA142000Block00256_00288.append screenA142000Block00288_00320

def screenA142000Rows00320_00384 : List CellEndpoint := screenA142000Rows00320_00352++screenA142000Rows00352_00384
theorem screenA142000Block00320_00384 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00320 screenA142000Boundary00384 screenA142000Rows00320_00384 :=
  screenA142000Block00320_00352.append screenA142000Block00352_00384

def screenA142000Rows00256_00384 : List CellEndpoint := screenA142000Rows00256_00320++screenA142000Rows00320_00384
theorem screenA142000Block00256_00384 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00256 screenA142000Boundary00384 screenA142000Rows00256_00384 :=
  screenA142000Block00256_00320.append screenA142000Block00320_00384

def screenA142000Rows00384_00448 : List CellEndpoint := screenA142000Rows00384_00416++screenA142000Rows00416_00448
theorem screenA142000Block00384_00448 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00384 screenA142000Boundary00448 screenA142000Rows00384_00448 :=
  screenA142000Block00384_00416.append screenA142000Block00416_00448

def screenA142000Rows00448_00512 : List CellEndpoint := screenA142000Rows00448_00480++screenA142000Rows00480_00512
theorem screenA142000Block00448_00512 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00448 screenA142000Boundary00512 screenA142000Rows00448_00512 :=
  screenA142000Block00448_00480.append screenA142000Block00480_00512

def screenA142000Rows00384_00512 : List CellEndpoint := screenA142000Rows00384_00448++screenA142000Rows00448_00512
theorem screenA142000Block00384_00512 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00384 screenA142000Boundary00512 screenA142000Rows00384_00512 :=
  screenA142000Block00384_00448.append screenA142000Block00448_00512

def screenA142000Rows00256_00512 : List CellEndpoint := screenA142000Rows00256_00384++screenA142000Rows00384_00512
theorem screenA142000Block00256_00512 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00256 screenA142000Boundary00512 screenA142000Rows00256_00512 :=
  screenA142000Block00256_00384.append screenA142000Block00384_00512

def screenA142000Rows00000_00512 : List CellEndpoint := screenA142000Rows00000_00256++screenA142000Rows00256_00512
theorem screenA142000Block00000_00512 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00000 screenA142000Boundary00512 screenA142000Rows00000_00512 :=
  screenA142000Block00000_00256.append screenA142000Block00256_00512

end V8.RealModel.ScreenGrid
