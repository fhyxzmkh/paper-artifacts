import V8Math.ScreenA125000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA125000Rows00000_00032 : List CellEndpoint := [
  ⟨6827919,8000000⟩,
  ⟨6626122,6983861⟩,
  ⟨6505298,6786520⟩,
  ⟨6418252,6668484⟩,
  ⟨6349948,6583506⟩,
  ⟨6293614,6516861⟩,
  ⟨6245606,6461919⟩,
  ⟨6203733,6415115⟩,
  ⟨6166573,6374306⟩,
  ⟨6133151,6338102⟩,
  ⟨6102767,6305548⟩,
  ⟨6074902,6275960⟩,
  ⟨6049161,6248832⟩,
  ⟨6025235,6223776⟩,
  ⟨6002879,6200493⟩,
  ⟨5981895,6178741⟩,
  ⟨5962119,6158327⟩,
  ⟨5943416,6139093⟩,
  ⟨5925674,6120905⟩,
  ⟨5908794,6103654⟩,
  ⟨5892696,6087244⟩,
  ⟨5877308,6071596⟩,
  ⟨5862569,6056641⟩,
  ⟨5848424,6042317⟩,
  ⟨5834825,6028573⟩,
  ⟨5821732,6015362⟩,
  ⟨5809107,6002643⟩,
  ⟨5796916,5990380⟩,
  ⟨5785130,5978540⟩,
  ⟨5773721,5967094⟩,
  ⟨5762667,5956017⟩,
  ⟨5751944,5945285⟩
]

theorem screenA125000Block00000_00032 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00000 screenA125000Boundary00032 screenA125000Rows00000_00032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 0 screenA125000Rows00000_00032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows00032_00064 : List CellEndpoint := [
  ⟨5741534,5934875⟩,
  ⟨5731417,5924770⟩,
  ⟨5721577,5914950⟩,
  ⟨5711999,5905400⟩,
  ⟨5702668,5896106⟩,
  ⟨5693573,5887052⟩,
  ⟨5684701,5878227⟩,
  ⟨5676041,5869620⟩,
  ⟨5667582,5861219⟩,
  ⟨5659316,5853014⟩,
  ⟨5651233,5844996⟩,
  ⟨5643326,5837157⟩,
  ⟨5635586,5829489⟩,
  ⟨5628007,5821983⟩,
  ⟨5620581,5814634⟩,
  ⟨5613302,5807435⟩,
  ⟨5606165,5800378⟩,
  ⟨5599164,5793459⟩,
  ⟨5592294,5786673⟩,
  ⟨5585549,5780013⟩,
  ⟨5578925,5773476⟩,
  ⟨5572418,5767057⟩,
  ⟨5566023,5760750⟩,
  ⟨5559737,5754554⟩,
  ⟨5553555,5748462⟩,
  ⟨5547474,5742473⟩,
  ⟨5541492,5736582⟩,
  ⟨5535604,5730786⟩,
  ⟨5529807,5725082⟩,
  ⟨5524099,5719467⟩,
  ⟨5518477,5713939⟩,
  ⟨5512939,5708494⟩
]

theorem screenA125000Block00032_00064 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00032 screenA125000Boundary00064 screenA125000Rows00032_00064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 32 screenA125000Rows00032_00064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows00064_00096 : List CellEndpoint := [
  ⟨5507481,5703129⟩,
  ⟨5502101,5697844⟩,
  ⟨5496798,5692634⟩,
  ⟨5491568,5687499⟩,
  ⟨5486410,5682435⟩,
  ⟨5481322,5677441⟩,
  ⟨5476302,5672514⟩,
  ⟨5471347,5667654⟩,
  ⟨5466457,5662858⟩,
  ⟨5461629,5658124⟩,
  ⟨5456862,5653451⟩,
  ⟨5452155,5648837⟩,
  ⟨5447505,5644281⟩,
  ⟨5442911,5639780⟩,
  ⟨5438373,5635335⟩,
  ⟨5433888,5630943⟩,
  ⟨5429455,5626603⟩,
  ⟨5425074,5622314⟩,
  ⟨5420742,5618074⟩,
  ⟨5416459,5613883⟩,
  ⟨5412223,5609739⟩,
  ⟨5408034,5605641⟩,
  ⟨5403891,5601589⟩,
  ⟨5399791,5597580⟩,
  ⟨5395736,5593615⟩,
  ⟨5391722,5589692⟩,
  ⟨5387751,5585810⟩,
  ⟨5383820,5581969⟩,
  ⟨5379928,5578167⟩,
  ⟨5376076,5574404⟩,
  ⟨5372262,5570678⟩,
  ⟨5368486,5566990⟩
]

theorem screenA125000Block00064_00096 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00064 screenA125000Boundary00096 screenA125000Rows00064_00096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 64 screenA125000Rows00064_00096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows00096_00128 : List CellEndpoint := [
  ⟨5364746,5563338⟩,
  ⟨5361042,5559722⟩,
  ⟨5357373,5556141⟩,
  ⟨5353739,5552594⟩,
  ⟨5350139,5549080⟩,
  ⟨5346572,5545599⟩,
  ⟨5343038,5542151⟩,
  ⟨5339535,5538734⟩,
  ⟨5336064,5535348⟩,
  ⟨5332624,5531993⟩,
  ⟨5329214,5528668⟩,
  ⟨5325833,5525372⟩,
  ⟨5322482,5522105⟩,
  ⟨5319160,5518866⟩,
  ⟨5315865,5515655⟩,
  ⟨5312599,5512471⟩,
  ⟨5309359,5509314⟩,
  ⟨5306146,5506184⟩,
  ⟨5302960,5503079⟩,
  ⟨5299799,5500000⟩,
  ⟨5296664,5496946⟩,
  ⟨5293553,5493916⟩,
  ⟨5290468,5490911⟩,
  ⟨5287406,5487930⟩,
  ⟨5284368,5484972⟩,
  ⟨5281353,5482037⟩,
  ⟨5278362,5479125⟩,
  ⟨5275393,5476235⟩,
  ⟨5272446,5473367⟩,
  ⟨5269522,5470521⟩,
  ⟨5266619,5467696⟩,
  ⟨5263737,5464892⟩
]

theorem screenA125000Block00096_00128 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00096 screenA125000Boundary00128 screenA125000Rows00096_00128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 96 screenA125000Rows00096_00128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows00128_00160 : List CellEndpoint := [
  ⟨5260876,5462109⟩,
  ⟨5258036,5459346⟩,
  ⟨5255216,5456603⟩,
  ⟨5252417,5453880⟩,
  ⟨5249637,5451176⟩,
  ⟨5246876,5448492⟩,
  ⟨5244135,5445826⟩,
  ⟨5241412,5443179⟩,
  ⟨5238708,5440550⟩,
  ⟨5236023,5437940⟩,
  ⟨5233356,5435347⟩,
  ⟨5230706,5432771⟩,
  ⟨5228074,5430213⟩,
  ⟨5225460,5427673⟩,
  ⟨5222862,5425149⟩,
  ⟨5220282,5422641⟩,
  ⟨5217718,5420150⟩,
  ⟨5215171,5417675⟩,
  ⟨5212640,5415216⟩,
  ⟨5210125,5412773⟩,
  ⟨5207625,5410346⟩,
  ⟨5205142,5407933⟩,
  ⟨5202673,5405536⟩,
  ⟨5200220,5403154⟩,
  ⟨5197782,5400786⟩,
  ⟨5195359,5398434⟩,
  ⟨5192950,5396095⟩,
  ⟨5190556,5393771⟩,
  ⟨5188176,5391460⟩,
  ⟨5185811,5389164⟩,
  ⟨5183459,5386881⟩,
  ⟨5181121,5384612⟩
]

theorem screenA125000Block00128_00160 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00128 screenA125000Boundary00160 screenA125000Rows00128_00160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 128 screenA125000Rows00128_00160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows00160_00192 : List CellEndpoint := [
  ⟨5178796,5382356⟩,
  ⟨5176485,5380113⟩,
  ⟨5174187,5377883⟩,
  ⟨5171903,5375666⟩,
  ⟨5169631,5373462⟩,
  ⟨5167372,5371270⟩,
  ⟨5165126,5369091⟩,
  ⟨5162892,5366924⟩,
  ⟨5160670,5364769⟩,
  ⟨5158461,5362626⟩,
  ⟨5156264,5360495⟩,
  ⟨5154079,5358376⟩,
  ⟨5151905,5356268⟩,
  ⟨5149744,5354172⟩,
  ⟨5147593,5352087⟩,
  ⟨5145455,5350013⟩,
  ⟨5143327,5347950⟩,
  ⟨5141211,5345898⟩,
  ⟨5139106,5343857⟩,
  ⟨5137011,5341827⟩,
  ⟨5134928,5339807⟩,
  ⟨5132855,5337798⟩,
  ⟨5130793,5335799⟩,
  ⟨5128741,5333811⟩,
  ⟨5126700,5331832⟩,
  ⟨5124669,5329864⟩,
  ⟨5122648,5327906⟩,
  ⟨5120637,5325957⟩,
  ⟨5118636,5324018⟩,
  ⟨5116644,5322089⟩,
  ⟨5114663,5320169⟩,
  ⟨5112691,5318259⟩
]

theorem screenA125000Block00160_00192 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00160 screenA125000Boundary00192 screenA125000Rows00160_00192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 160 screenA125000Rows00160_00192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows00192_00224 : List CellEndpoint := [
  ⟨5110729,5316358⟩,
  ⟨5108776,5314466⟩,
  ⟨5106832,5312583⟩,
  ⟨5104898,5310710⟩,
  ⟨5102973,5308845⟩,
  ⟨5101057,5306990⟩,
  ⟨5099150,5305143⟩,
  ⟨5097252,5303305⟩,
  ⟨5095363,5301475⟩,
  ⟨5093482,5299654⟩,
  ⟨5091610,5297841⟩,
  ⟨5089747,5296037⟩,
  ⟨5087892,5294241⟩,
  ⟨5086045,5292454⟩,
  ⟨5084207,5290674⟩,
  ⟨5082377,5288902⟩,
  ⟨5080555,5287139⟩,
  ⟨5078741,5285383⟩,
  ⟨5076936,5283636⟩,
  ⟨5075138,5281896⟩,
  ⟨5073348,5280163⟩,
  ⟨5071566,5278439⟩,
  ⟨5069792,5276721⟩,
  ⟨5068025,5275012⟩,
  ⟨5066266,5273310⟩,
  ⟨5064514,5271615⟩,
  ⟨5062770,5269927⟩,
  ⟨5061034,5268247⟩,
  ⟨5059304,5266573⟩,
  ⟨5057582,5264907⟩,
  ⟨5055867,5263248⟩,
  ⟨5054159,5261596⟩
]

theorem screenA125000Block00192_00224 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00192 screenA125000Boundary00224 screenA125000Rows00192_00224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 192 screenA125000Rows00192_00224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows00224_00256 : List CellEndpoint := [
  ⟨5052458,5259951⟩,
  ⟨5050765,5258312⟩,
  ⟨5049078,5256681⟩,
  ⟨5047398,5255056⟩,
  ⟨5045725,5253438⟩,
  ⟨5044059,5251826⟩,
  ⟨5042399,5250221⟩,
  ⟨5040746,5248623⟩,
  ⟨5039100,5247031⟩,
  ⟨5037460,5245445⟩,
  ⟨5035827,5243866⟩,
  ⟨5034200,5242293⟩,
  ⟨5032580,5240726⟩,
  ⟨5030966,5239165⟩,
  ⟨5029358,5237611⟩,
  ⟨5027756,5236063⟩,
  ⟨5026161,5234520⟩,
  ⟨5024572,5232984⟩,
  ⟨5022988,5231454⟩,
  ⟨5021411,5229929⟩,
  ⟨5019840,5228410⟩,
  ⟨5018275,5226898⟩,
  ⟨5016716,5225390⟩,
  ⟨5015162,5223889⟩,
  ⟨5013615,5222393⟩,
  ⟨5012073,5220903⟩,
  ⟨5010537,5219419⟩,
  ⟨5009006,5217940⟩,
  ⟨5007481,5216466⟩,
  ⟨5005962,5214998⟩,
  ⟨5004448,5213535⟩,
  ⟨5002940,5212078⟩
]

theorem screenA125000Block00224_00256 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00224 screenA125000Boundary00256 screenA125000Rows00224_00256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 224 screenA125000Rows00224_00256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows00256_00288 : List CellEndpoint := [
  ⟨5001437,5210626⟩,
  ⟨4999940,5209180⟩,
  ⟨4998448,5207738⟩,
  ⟨4996961,5206302⟩,
  ⟨4995480,5204871⟩,
  ⟨4994004,5203445⟩,
  ⟨4992533,5202024⟩,
  ⟨4991067,5200608⟩,
  ⟨4989607,5199197⟩,
  ⟨4988151,5197792⟩,
  ⟨4986701,5196391⟩,
  ⟨4985256,5194995⟩,
  ⟨4983815,5193604⟩,
  ⟨4982380,5192217⟩,
  ⟨4980950,5190836⟩,
  ⟨4979524,5189459⟩,
  ⟨4978103,5188087⟩,
  ⟨4976687,5186720⟩,
  ⟨4975276,5185357⟩,
  ⟨4973870,5183999⟩,
  ⟨4972468,5182646⟩,
  ⟨4971071,5181297⟩,
  ⟨4969679,5179953⟩,
  ⟨4968291,5178613⟩,
  ⟨4966908,5177278⟩,
  ⟨4965530,5175947⟩,
  ⟨4964156,5174621⟩,
  ⟨4962786,5173298⟩,
  ⟨4961421,5171981⟩,
  ⟨4960060,5170667⟩,
  ⟨4958704,5169358⟩,
  ⟨4957352,5168053⟩
]

theorem screenA125000Block00256_00288 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00256 screenA125000Boundary00288 screenA125000Rows00256_00288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 256 screenA125000Rows00256_00288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows00288_00320 : List CellEndpoint := [
  ⟨4956005,5166753⟩,
  ⟨4954662,5165456⟩,
  ⟨4953323,5164164⟩,
  ⟨4951988,5162876⟩,
  ⟨4950658,5161592⟩,
  ⟨4949331,5160312⟩,
  ⟨4948009,5159036⟩,
  ⟨4946691,5157764⟩,
  ⟨4945378,5156497⟩,
  ⟨4944068,5155233⟩,
  ⟨4942762,5153973⟩,
  ⟨4941461,5152717⟩,
  ⟨4940163,5151465⟩,
  ⟨4938870,5150217⟩,
  ⟨4937580,5148973⟩,
  ⟨4936294,5147732⟩,
  ⟨4935013,5146496⟩,
  ⟨4933735,5145263⟩,
  ⟨4932461,5144034⟩,
  ⟨4931190,5142808⟩,
  ⟨4929924,5141587⟩,
  ⟨4928662,5140369⟩,
  ⟨4927403,5139155⟩,
  ⟨4926148,5137944⟩,
  ⟨4924896,5136737⟩,
  ⟨4923649,5135534⟩,
  ⟨4922405,5134334⟩,
  ⟨4921164,5133138⟩,
  ⟨4919928,5131945⟩,
  ⟨4918695,5130756⟩,
  ⟨4917465,5129570⟩,
  ⟨4916239,5128388⟩
]

theorem screenA125000Block00288_00320 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00288 screenA125000Boundary00320 screenA125000Rows00288_00320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 288 screenA125000Rows00288_00320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows00320_00352 : List CellEndpoint := [
  ⟨4915017,5127209⟩,
  ⟨4913798,5126033⟩,
  ⟨4912582,5124861⟩,
  ⟨4911371,5123693⟩,
  ⟨4910162,5122528⟩,
  ⟨4908957,5121366⟩,
  ⟨4907756,5120207⟩,
  ⟨4906557,5119052⟩,
  ⟨4905363,5117900⟩,
  ⟨4904171,5116751⟩,
  ⟨4902983,5115606⟩,
  ⟨4901798,5114463⟩,
  ⟨4900617,5113324⟩,
  ⟨4899438,5112189⟩,
  ⟨4898263,5111056⟩,
  ⟨4897092,5109926⟩,
  ⟨4895923,5108800⟩,
  ⟨4894758,5107677⟩,
  ⟨4893596,5106556⟩,
  ⟨4892437,5105439⟩,
  ⟨4891281,5104325⟩,
  ⟨4890128,5103214⟩,
  ⟨4888979,5102106⟩,
  ⟨4887832,5101001⟩,
  ⟨4886689,5099900⟩,
  ⟨4885549,5098801⟩,
  ⟨4884411,5097705⟩,
  ⟨4883277,5096611⟩,
  ⟨4882146,5095521⟩,
  ⟨4881018,5094434⟩,
  ⟨4879892,5093350⟩,
  ⟨4878770,5092268⟩
]

theorem screenA125000Block00320_00352 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00320 screenA125000Boundary00352 screenA125000Rows00320_00352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 320 screenA125000Rows00320_00352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows00352_00384 : List CellEndpoint := [
  ⟨4877651,5091190⟩,
  ⟨4876534,5090114⟩,
  ⟨4875421,5089041⟩,
  ⟨4874310,5087971⟩,
  ⟨4873203,5086904⟩,
  ⟨4872098,5085839⟩,
  ⟨4870996,5084777⟩,
  ⟨4869896,5083718⟩,
  ⟨4868800,5082662⟩,
  ⟨4867707,5081609⟩,
  ⟨4866616,5080558⟩,
  ⟨4865528,5079510⟩,
  ⟨4864443,5078464⟩,
  ⟨4863360,5077421⟩,
  ⟨4862280,5076381⟩,
  ⟨4861203,5075344⟩,
  ⟨4860129,5074309⟩,
  ⟨4859057,5073277⟩,
  ⟨4857988,5072247⟩,
  ⟨4856922,5071220⟩,
  ⟨4855858,5070196⟩,
  ⟨4854797,5069174⟩,
  ⟨4853739,5068154⟩,
  ⟨4852683,5067137⟩,
  ⟨4851630,5066123⟩,
  ⟨4850579,5065111⟩,
  ⟨4849531,5064102⟩,
  ⟨4848485,5063095⟩,
  ⟨4847442,5062091⟩,
  ⟨4846402,5061089⟩,
  ⟨4845364,5060089⟩,
  ⟨4844329,5059092⟩
]

theorem screenA125000Block00352_00384 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00352 screenA125000Boundary00384 screenA125000Rows00352_00384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 352 screenA125000Rows00352_00384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows00384_00416 : List CellEndpoint := [
  ⟨4843296,5058098⟩,
  ⟨4842265,5057105⟩,
  ⟨4841237,5056115⟩,
  ⟨4840212,5055128⟩,
  ⟨4839188,5054143⟩,
  ⟨4838168,5053160⟩,
  ⟨4837149,5052180⟩,
  ⟨4836133,5051202⟩,
  ⟨4835120,5050226⟩,
  ⟨4834109,5049253⟩,
  ⟨4833100,5048281⟩,
  ⟨4832094,5047313⟩,
  ⟨4831090,5046346⟩,
  ⟨4830088,5045382⟩,
  ⟨4829089,5044420⟩,
  ⟨4828091,5043460⟩,
  ⟨4827097,5042502⟩,
  ⟨4826104,5041547⟩,
  ⟨4825114,5040594⟩,
  ⟨4824126,5039643⟩,
  ⟨4823140,5038694⟩,
  ⟨4822157,5037748⟩,
  ⟨4821176,5036803⟩,
  ⟨4820197,5035861⟩,
  ⟨4819220,5034921⟩,
  ⟨4818245,5033983⟩,
  ⟨4817273,5033047⟩,
  ⟨4816303,5032113⟩,
  ⟨4815335,5031182⟩,
  ⟨4814369,5030252⟩,
  ⟨4813405,5029325⟩,
  ⟨4812443,5028399⟩
]

theorem screenA125000Block00384_00416 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00384 screenA125000Boundary00416 screenA125000Rows00384_00416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 384 screenA125000Rows00384_00416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows00416_00448 : List CellEndpoint := [
  ⟨4811484,5027476⟩,
  ⟨4810526,5026555⟩,
  ⟨4809571,5025636⟩,
  ⟨4808618,5024719⟩,
  ⟨4807667,5023804⟩,
  ⟨4806718,5022891⟩,
  ⟨4805771,5021979⟩,
  ⟨4804826,5021070⟩,
  ⟨4803884,5020163⟩,
  ⟨4802943,5019258⟩,
  ⟨4802004,5018355⟩,
  ⟨4801068,5017454⟩,
  ⟨4800133,5016555⟩,
  ⟨4799200,5015658⟩,
  ⟨4798270,5014762⟩,
  ⟨4797341,5013869⟩,
  ⟨4796414,5012978⟩,
  ⟨4795490,5012088⟩,
  ⟨4794567,5011200⟩,
  ⟨4793646,5010315⟩,
  ⟨4792727,5009431⟩,
  ⟨4791811,5008549⟩,
  ⟨4790896,5007669⟩,
  ⟨4789983,5006791⟩,
  ⟨4789071,5005914⟩,
  ⟨4788162,5005040⟩,
  ⟨4787255,5004167⟩,
  ⟨4786349,5003296⟩,
  ⟨4785446,5002427⟩,
  ⟨4784544,5001560⟩,
  ⟨4783644,5000695⟩,
  ⟨4782746,4999831⟩
]

theorem screenA125000Block00416_00448 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00416 screenA125000Boundary00448 screenA125000Rows00416_00448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 416 screenA125000Rows00416_00448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows00448_00480 : List CellEndpoint := [
  ⟨4781850,4998969⟩,
  ⟨4780956,4998109⟩,
  ⟨4780063,4997251⟩,
  ⟨4779173,4996394⟩,
  ⟨4778284,4995540⟩,
  ⟨4777397,4994687⟩,
  ⟨4776512,4993836⟩,
  ⟨4775628,4992986⟩,
  ⟨4774747,4992138⟩,
  ⟨4773867,4991292⟩,
  ⟨4772989,4990448⟩,
  ⟨4772112,4989605⟩,
  ⟨4771238,4988764⟩,
  ⟨4770365,4987925⟩,
  ⟨4769494,4987088⟩,
  ⟨4768625,4986252⟩,
  ⟨4767757,4985418⟩,
  ⟨4766891,4984585⟩,
  ⟨4766027,4983754⟩,
  ⟨4765164,4982925⟩,
  ⟨4764303,4982098⟩,
  ⟨4763444,4981272⟩,
  ⟨4762587,4980447⟩,
  ⟨4761731,4979625⟩,
  ⟨4760877,4978804⟩,
  ⟨4760025,4977984⟩,
  ⟨4759174,4977167⟩,
  ⟨4758325,4976350⟩,
  ⟨4757477,4975536⟩,
  ⟨4756631,4974723⟩,
  ⟨4755787,4973911⟩,
  ⟨4754945,4973101⟩
]

theorem screenA125000Block00448_00480 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00448 screenA125000Boundary00480 screenA125000Rows00448_00480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 448 screenA125000Rows00448_00480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows00480_00512 : List CellEndpoint := [
  ⟨4754104,4972293⟩,
  ⟨4753264,4971486⟩,
  ⟨4752427,4970681⟩,
  ⟨4751590,4969877⟩,
  ⟨4750756,4969075⟩,
  ⟨4749923,4968275⟩,
  ⟨4749091,4967476⟩,
  ⟨4748262,4966678⟩,
  ⟨4747433,4965882⟩,
  ⟨4746606,4965088⟩,
  ⟨4745781,4964295⟩,
  ⟨4744958,4963503⟩,
  ⟨4744136,4962713⟩,
  ⟨4743315,4961925⟩,
  ⟨4742496,4961138⟩,
  ⟨4741679,4960352⟩,
  ⟨4740863,4959568⟩,
  ⟨4740048,4958785⟩,
  ⟨4739235,4958004⟩,
  ⟨4738424,4957224⟩,
  ⟨4737614,4956446⟩,
  ⟨4736805,4955669⟩,
  ⟨4735998,4954894⟩,
  ⟨4735193,4954120⟩,
  ⟨4734389,4953347⟩,
  ⟨4733586,4952576⟩,
  ⟨4732785,4951807⟩,
  ⟨4731985,4951038⟩,
  ⟨4731187,4950271⟩,
  ⟨4730390,4949506⟩,
  ⟨4729595,4948742⟩,
  ⟨4728801,4947979⟩
]

theorem screenA125000Block00480_00512 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00480 screenA125000Boundary00512 screenA125000Rows00480_00512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 480 screenA125000Rows00480_00512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows00000_00064 : List CellEndpoint := screenA125000Rows00000_00032++screenA125000Rows00032_00064
theorem screenA125000Block00000_00064 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00000 screenA125000Boundary00064 screenA125000Rows00000_00064 :=
  screenA125000Block00000_00032.append screenA125000Block00032_00064

def screenA125000Rows00064_00128 : List CellEndpoint := screenA125000Rows00064_00096++screenA125000Rows00096_00128
theorem screenA125000Block00064_00128 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00064 screenA125000Boundary00128 screenA125000Rows00064_00128 :=
  screenA125000Block00064_00096.append screenA125000Block00096_00128

def screenA125000Rows00000_00128 : List CellEndpoint := screenA125000Rows00000_00064++screenA125000Rows00064_00128
theorem screenA125000Block00000_00128 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00000 screenA125000Boundary00128 screenA125000Rows00000_00128 :=
  screenA125000Block00000_00064.append screenA125000Block00064_00128

def screenA125000Rows00128_00192 : List CellEndpoint := screenA125000Rows00128_00160++screenA125000Rows00160_00192
theorem screenA125000Block00128_00192 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00128 screenA125000Boundary00192 screenA125000Rows00128_00192 :=
  screenA125000Block00128_00160.append screenA125000Block00160_00192

def screenA125000Rows00192_00256 : List CellEndpoint := screenA125000Rows00192_00224++screenA125000Rows00224_00256
theorem screenA125000Block00192_00256 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00192 screenA125000Boundary00256 screenA125000Rows00192_00256 :=
  screenA125000Block00192_00224.append screenA125000Block00224_00256

def screenA125000Rows00128_00256 : List CellEndpoint := screenA125000Rows00128_00192++screenA125000Rows00192_00256
theorem screenA125000Block00128_00256 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00128 screenA125000Boundary00256 screenA125000Rows00128_00256 :=
  screenA125000Block00128_00192.append screenA125000Block00192_00256

def screenA125000Rows00000_00256 : List CellEndpoint := screenA125000Rows00000_00128++screenA125000Rows00128_00256
theorem screenA125000Block00000_00256 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00000 screenA125000Boundary00256 screenA125000Rows00000_00256 :=
  screenA125000Block00000_00128.append screenA125000Block00128_00256

def screenA125000Rows00256_00320 : List CellEndpoint := screenA125000Rows00256_00288++screenA125000Rows00288_00320
theorem screenA125000Block00256_00320 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00256 screenA125000Boundary00320 screenA125000Rows00256_00320 :=
  screenA125000Block00256_00288.append screenA125000Block00288_00320

def screenA125000Rows00320_00384 : List CellEndpoint := screenA125000Rows00320_00352++screenA125000Rows00352_00384
theorem screenA125000Block00320_00384 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00320 screenA125000Boundary00384 screenA125000Rows00320_00384 :=
  screenA125000Block00320_00352.append screenA125000Block00352_00384

def screenA125000Rows00256_00384 : List CellEndpoint := screenA125000Rows00256_00320++screenA125000Rows00320_00384
theorem screenA125000Block00256_00384 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00256 screenA125000Boundary00384 screenA125000Rows00256_00384 :=
  screenA125000Block00256_00320.append screenA125000Block00320_00384

def screenA125000Rows00384_00448 : List CellEndpoint := screenA125000Rows00384_00416++screenA125000Rows00416_00448
theorem screenA125000Block00384_00448 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00384 screenA125000Boundary00448 screenA125000Rows00384_00448 :=
  screenA125000Block00384_00416.append screenA125000Block00416_00448

def screenA125000Rows00448_00512 : List CellEndpoint := screenA125000Rows00448_00480++screenA125000Rows00480_00512
theorem screenA125000Block00448_00512 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00448 screenA125000Boundary00512 screenA125000Rows00448_00512 :=
  screenA125000Block00448_00480.append screenA125000Block00480_00512

def screenA125000Rows00384_00512 : List CellEndpoint := screenA125000Rows00384_00448++screenA125000Rows00448_00512
theorem screenA125000Block00384_00512 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00384 screenA125000Boundary00512 screenA125000Rows00384_00512 :=
  screenA125000Block00384_00448.append screenA125000Block00448_00512

def screenA125000Rows00256_00512 : List CellEndpoint := screenA125000Rows00256_00384++screenA125000Rows00384_00512
theorem screenA125000Block00256_00512 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00256 screenA125000Boundary00512 screenA125000Rows00256_00512 :=
  screenA125000Block00256_00384.append screenA125000Block00384_00512

def screenA125000Rows00000_00512 : List CellEndpoint := screenA125000Rows00000_00256++screenA125000Rows00256_00512
theorem screenA125000Block00000_00512 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00000 screenA125000Boundary00512 screenA125000Rows00000_00512 :=
  screenA125000Block00000_00256.append screenA125000Block00256_00512

end V8.RealModel.ScreenGrid
