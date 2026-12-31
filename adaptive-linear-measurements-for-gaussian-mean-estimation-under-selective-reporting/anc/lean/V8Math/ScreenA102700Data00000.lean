import V8Math.ScreenA102700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA102700Rows00000_00032 : List CellEndpoint := [
  ⟨6797351,8000000⟩,
  ⟨6594656,6953952⟩,
  ⟨6473270,6755772⟩,
  ⟨6385806,6637212⟩,
  ⟨6317167,6551844⟩,
  ⟨6260552,6484888⟩,
  ⟨6212300,6429684⟩,
  ⟨6170212,6382655⟩,
  ⟨6132859,6341646⟩,
  ⟨6099260,6305263⟩,
  ⟨6068715,6272546⟩,
  ⟨6040700,6242809⟩,
  ⟨6014820,6215542⟩,
  ⟨5990764,6190359⟩,
  ⟨5968285,6166955⟩,
  ⟨5947184,6145090⟩,
  ⟨5927298,6124569⟩,
  ⟨5908491,6105233⟩,
  ⟨5890649,6086949⟩,
  ⟨5873674,6069606⟩,
  ⟨5857484,6053109⟩,
  ⟨5842009,6037377⟩,
  ⟨5827184,6022340⟩,
  ⟨5812957,6007939⟩,
  ⟨5799280,5994120⟩,
  ⟨5786111,5980836⟩,
  ⟨5773412,5968047⟩,
  ⟨5761149,5955716⟩,
  ⟨5749293,5943811⟩,
  ⟨5737818,5932302⟩,
  ⟨5726698,5921163⟩,
  ⟨5715911,5910370⟩
]

theorem screenA102700Block00000_00032 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00000 screenA102700Boundary00032 screenA102700Rows00000_00032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 0 screenA102700Rows00000_00032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows00032_00064 : List CellEndpoint := [
  ⟨5705438,5899902⟩,
  ⟨5695261,5889740⟩,
  ⟨5685361,5879865⟩,
  ⟨5675726,5870261⟩,
  ⟨5666339,5860913⟩,
  ⟨5657188,5851808⟩,
  ⟨5648262,5842933⟩,
  ⟨5639549,5834276⟩,
  ⟨5631039,5825826⟩,
  ⟨5622722,5817574⟩,
  ⟨5614589,5809510⟩,
  ⟨5606633,5801626⟩,
  ⟨5598845,5793913⟩,
  ⟨5591219,5786364⟩,
  ⟨5583747,5778971⟩,
  ⟨5576423,5771730⟩,
  ⟨5569241,5764632⟩,
  ⟨5562196,5757672⟩,
  ⟨5555283,5750846⟩,
  ⟨5548495,5744147⟩,
  ⟨5541830,5737571⟩,
  ⟨5535281,5731113⟩,
  ⟨5528846,5724770⟩,
  ⟨5522520,5718536⟩,
  ⟨5516299,5712408⟩,
  ⟨5510179,5706383⟩,
  ⟨5504158,5700457⟩,
  ⟨5498233,5694626⟩,
  ⟨5492399,5688888⟩,
  ⟨5486654,5683239⟩,
  ⟨5480996,5677677⟩,
  ⟨5475422,5672199⟩
]

theorem screenA102700Block00032_00064 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00032 screenA102700Boundary00064 screenA102700Rows00032_00064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 32 screenA102700Rows00032_00064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows00064_00096 : List CellEndpoint := [
  ⟨5469929,5666803⟩,
  ⟨5464514,5661485⟩,
  ⟨5459176,5656244⟩,
  ⟨5453913,5651077⟩,
  ⟨5448721,5645982⟩,
  ⟨5443600,5640958⟩,
  ⟨5438547,5636001⟩,
  ⟨5433560,5631111⟩,
  ⟨5428637,5626285⟩,
  ⟨5423778,5621522⟩,
  ⟨5418980,5616820⟩,
  ⟨5414241,5612178⟩,
  ⟨5409561,5607594⟩,
  ⟨5404937,5603066⟩,
  ⟨5400368,5598593⟩,
  ⟨5395854,5594173⟩,
  ⟨5391392,5589806⟩,
  ⟨5386981,5585490⟩,
  ⟨5382620,5581224⟩,
  ⟨5378309,5577007⟩,
  ⟨5374045,5572837⟩,
  ⟨5369828,5568714⟩,
  ⟨5365656,5564636⟩,
  ⟨5361530,5560602⟩,
  ⟨5357447,5556612⟩,
  ⟨5353406,5552664⟩,
  ⟨5349408,5548758⟩,
  ⟨5345450,5544892⟩,
  ⟨5341533,5541067⟩,
  ⟨5337655,5537280⟩,
  ⟨5333815,5533531⟩,
  ⟨5330013,5529819⟩
]

theorem screenA102700Block00064_00096 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00064 screenA102700Boundary00096 screenA102700Rows00064_00096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 64 screenA102700Rows00064_00096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows00096_00128 : List CellEndpoint := [
  ⟨5326248,5526144⟩,
  ⟨5322519,5522505⟩,
  ⟨5318825,5518901⟩,
  ⟨5315166,5515331⟩,
  ⟨5311541,5511795⟩,
  ⟨5307950,5508292⟩,
  ⟨5304391,5504822⟩,
  ⟨5300865,5501383⟩,
  ⟨5297370,5497976⟩,
  ⟨5293906,5494599⟩,
  ⟨5290473,5491252⟩,
  ⟨5287069,5487935⟩,
  ⟨5283695,5484647⟩,
  ⟨5280349,5481387⟩,
  ⟨5277032,5478155⟩,
  ⟨5273743,5474951⟩,
  ⟨5270481,5471774⟩,
  ⟨5267246,5468623⟩,
  ⟨5264037,5465498⟩,
  ⟨5260855,5462399⟩,
  ⟨5257698,5459325⟩,
  ⟨5254566,5456276⟩,
  ⟨5251458,5453252⟩,
  ⟨5248375,5450251⟩,
  ⟨5245316,5447274⟩,
  ⟨5242280,5444320⟩,
  ⟨5239268,5441389⟩,
  ⟨5236278,5438480⟩,
  ⟨5233311,5435593⟩,
  ⟨5230366,5432728⟩,
  ⟨5227443,5429885⟩,
  ⟨5224541,5427063⟩
]

theorem screenA102700Block00096_00128 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00096 screenA102700Boundary00128 screenA102700Rows00096_00128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 96 screenA102700Rows00096_00128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows00128_00160 : List CellEndpoint := [
  ⟨5221660,5424261⟩,
  ⟨5218800,5421480⟩,
  ⟨5215960,5418719⟩,
  ⟨5213140,5415978⟩,
  ⟨5210341,5413256⟩,
  ⟨5207561,5410554⟩,
  ⟨5204800,5407871⟩,
  ⟨5202058,5405206⟩,
  ⟨5199335,5402560⟩,
  ⟨5196631,5399932⟩,
  ⟨5193944,5397322⟩,
  ⟨5191276,5394730⟩,
  ⟨5188625,5392155⟩,
  ⟨5185992,5389597⟩,
  ⟨5183376,5387056⟩,
  ⟨5180777,5384532⟩,
  ⟨5178195,5382025⟩,
  ⟨5175630,5379533⟩,
  ⟨5173081,5377058⟩,
  ⟨5170547,5374598⟩,
  ⟨5168030,5372155⟩,
  ⟨5165529,5369726⟩,
  ⟨5163043,5367313⟩,
  ⟨5160572,5364915⟩,
  ⟨5158116,5362531⟩,
  ⟨5155676,5360163⟩,
  ⟨5153250,5357808⟩,
  ⟨5150838,5355469⟩,
  ⟨5148441,5353143⟩,
  ⟨5146058,5350831⟩,
  ⟨5143690,5348532⟩,
  ⟨5141335,5346248⟩
]

theorem screenA102700Block00128_00160 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00128 screenA102700Boundary00160 screenA102700Rows00128_00160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 128 screenA102700Rows00128_00160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows00160_00192 : List CellEndpoint := [
  ⟨5138993,5343977⟩,
  ⟨5136665,5341719⟩,
  ⟨5134351,5339474⟩,
  ⟨5132050,5337242⟩,
  ⟨5129761,5335023⟩,
  ⟨5127486,5332816⟩,
  ⟨5125223,5330622⟩,
  ⟨5122973,5328440⟩,
  ⟨5120736,5326271⟩,
  ⟨5118510,5324114⟩,
  ⟨5116297,5321968⟩,
  ⟨5114096,5319834⟩,
  ⟨5111907,5317712⟩,
  ⟨5109729,5315601⟩,
  ⟨5107563,5313502⟩,
  ⟨5105409,5311414⟩,
  ⟨5103266,5309337⟩,
  ⟨5101134,5307272⟩,
  ⟨5099013,5305217⟩,
  ⟨5096903,5303173⟩,
  ⟨5094804,5301139⟩,
  ⟨5092716,5299116⟩,
  ⟨5090639,5297104⟩,
  ⟨5088572,5295101⟩,
  ⟨5086516,5293109⟩,
  ⟨5084469,5291127⟩,
  ⟨5082433,5289155⟩,
  ⟨5080408,5287193⟩,
  ⟨5078392,5285241⟩,
  ⟨5076386,5283299⟩,
  ⟨5074390,5281366⟩,
  ⟨5072403,5279442⟩
]

theorem screenA102700Block00160_00192 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00160 screenA102700Boundary00192 screenA102700Rows00160_00192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 160 screenA102700Rows00160_00192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows00192_00224 : List CellEndpoint := [
  ⟨5070426,5277528⟩,
  ⟨5068459,5275623⟩,
  ⟨5066501,5273728⟩,
  ⟨5064552,5271841⟩,
  ⟨5062613,5269964⟩,
  ⟨5060683,5268095⟩,
  ⟨5058761,5266235⟩,
  ⟨5056849,5264384⟩,
  ⟨5054946,5262542⟩,
  ⟨5053051,5260709⟩,
  ⟨5051165,5258883⟩,
  ⟨5049288,5257067⟩,
  ⟨5047419,5255258⟩,
  ⟨5045559,5253458⟩,
  ⟨5043707,5251666⟩,
  ⟨5041863,5249882⟩,
  ⟨5040028,5248106⟩,
  ⟨5038200,5246339⟩,
  ⟨5036381,5244579⟩,
  ⟨5034570,5242826⟩,
  ⟨5032766,5241082⟩,
  ⟨5030971,5239345⟩,
  ⟨5029183,5237616⟩,
  ⟨5027403,5235894⟩,
  ⟨5025631,5234180⟩,
  ⟨5023866,5232473⟩,
  ⟨5022109,5230774⟩,
  ⟨5020359,5229082⟩,
  ⟨5018616,5227397⟩,
  ⟨5016881,5225719⟩,
  ⟨5015153,5224048⟩,
  ⟨5013432,5222384⟩
]

theorem screenA102700Block00192_00224 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00192 screenA102700Boundary00224 screenA102700Rows00192_00224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 192 screenA102700Rows00192_00224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows00224_00256 : List CellEndpoint := [
  ⟨5011719,5220728⟩,
  ⟨5010012,5219078⟩,
  ⟨5008313,5217435⟩,
  ⟨5006620,5215798⟩,
  ⟨5004934,5214169⟩,
  ⟨5003255,5212546⟩,
  ⟨5001583,5210929⟩,
  ⟨4999917,5209320⟩,
  ⟨4998259,5207716⟩,
  ⟨4996606,5206119⟩,
  ⟨4994961,5204529⟩,
  ⟨4993321,5202945⟩,
  ⟨4991689,5201367⟩,
  ⟨4990062,5199795⟩,
  ⟨4988442,5198230⟩,
  ⟨4986828,5196670⟩,
  ⟨4985221,5195117⟩,
  ⟨4983619,5193570⟩,
  ⟨4982024,5192029⟩,
  ⟨4980435,5190493⟩,
  ⟨4978852,5188964⟩,
  ⟨4977274,5187440⟩,
  ⟨4975703,5185922⟩,
  ⟨4974138,5184410⟩,
  ⟨4972578,5182904⟩,
  ⟨4971025,5181403⟩,
  ⟨4969477,5179908⟩,
  ⟨4967934,5178418⟩,
  ⟨4966398,5176934⟩,
  ⟨4964867,5175456⟩,
  ⟨4963341,5173983⟩,
  ⟨4961821,5172515⟩
]

theorem screenA102700Block00224_00256 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00224 screenA102700Boundary00256 screenA102700Rows00224_00256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 224 screenA102700Rows00224_00256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows00256_00288 : List CellEndpoint := [
  ⟨4960307,5171053⟩,
  ⟨4958798,5169596⟩,
  ⟨4957295,5168144⟩,
  ⟨4955797,5166697⟩,
  ⟨4954304,5165256⟩,
  ⟨4952816,5163820⟩,
  ⟨4951334,5162389⟩,
  ⟨4949857,5160963⟩,
  ⟨4948385,5159542⟩,
  ⟨4946918,5158126⟩,
  ⟨4945457,5156715⟩,
  ⟨4944000,5155309⟩,
  ⟨4942549,5153908⟩,
  ⟨4941102,5152511⟩,
  ⟨4939660,5151120⟩,
  ⟨4938224,5149733⟩,
  ⟨4936792,5148351⟩,
  ⟨4935365,5146974⟩,
  ⟨4933943,5145602⟩,
  ⟨4932526,5144234⟩,
  ⟨4931113,5142871⟩,
  ⟨4929705,5141512⟩,
  ⟨4928302,5140158⟩,
  ⟨4926903,5138809⟩,
  ⟨4925509,5137464⟩,
  ⟨4924120,5136123⟩,
  ⟨4922735,5134787⟩,
  ⟨4921355,5133456⟩,
  ⟨4919979,5132128⟩,
  ⟨4918608,5130805⟩,
  ⟨4917241,5129487⟩,
  ⟨4915879,5128172⟩
]

theorem screenA102700Block00256_00288 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00256 screenA102700Boundary00288 screenA102700Rows00256_00288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 256 screenA102700Rows00256_00288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows00288_00320 : List CellEndpoint := [
  ⟨4914521,5126862⟩,
  ⟨4913167,5125556⟩,
  ⟨4911817,5124255⟩,
  ⟨4910472,5122957⟩,
  ⟨4909131,5121664⟩,
  ⟨4907795,5120375⟩,
  ⟨4906462,5119089⟩,
  ⟨4905134,5117808⟩,
  ⟨4903810,5116531⟩,
  ⟨4902490,5115258⟩,
  ⟨4901174,5113989⟩,
  ⟨4899862,5112724⟩,
  ⟨4898554,5111463⟩,
  ⟨4897250,5110206⟩,
  ⟨4895951,5108952⟩,
  ⟨4894655,5107703⟩,
  ⟨4893363,5106457⟩,
  ⟨4892075,5105215⟩,
  ⟨4890791,5103977⟩,
  ⟨4889510,5102743⟩,
  ⟨4888234,5101512⟩,
  ⟨4886961,5100286⟩,
  ⟨4885693,5099062⟩,
  ⟨4884428,5097843⟩,
  ⟨4883166,5096627⟩,
  ⟨4881909,5095415⟩,
  ⟨4880655,5094206⟩,
  ⟨4879405,5093001⟩,
  ⟨4878158,5091799⟩,
  ⟨4876915,5090601⟩,
  ⟨4875676,5089407⟩,
  ⟨4874440,5088216⟩
]

theorem screenA102700Block00288_00320 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00288 screenA102700Boundary00320 screenA102700Rows00288_00320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 288 screenA102700Rows00288_00320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows00320_00352 : List CellEndpoint := [
  ⟨4873208,5087028⟩,
  ⟨4871979,5085844⟩,
  ⟨4870754,5084664⟩,
  ⟨4869533,5083486⟩,
  ⟨4868315,5082313⟩,
  ⟨4867100,5081142⟩,
  ⟨4865889,5079975⟩,
  ⟨4864681,5078811⟩,
  ⟨4863477,5077651⟩,
  ⟨4862276,5076493⟩,
  ⟨4861078,5075339⟩,
  ⟨4859884,5074189⟩,
  ⟨4858693,5073041⟩,
  ⟨4857505,5071897⟩,
  ⟨4856321,5070756⟩,
  ⟨4855140,5069618⟩,
  ⟨4853962,5068483⟩,
  ⟨4852787,5067352⟩,
  ⟨4851616,5066223⟩,
  ⟨4850447,5065098⟩,
  ⟨4849282,5063975⟩,
  ⟨4848120,5062856⟩,
  ⟨4846961,5061740⟩,
  ⟨4845806,5060627⟩,
  ⟨4844653,5059517⟩,
  ⟨4843504,5058409⟩,
  ⟨4842357,5057305⟩,
  ⟨4841214,5056204⟩,
  ⟨4840073,5055106⟩,
  ⟨4838936,5054010⟩,
  ⟨4837802,5052918⟩,
  ⟨4836670,5051828⟩
]

theorem screenA102700Block00320_00352 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00320 screenA102700Boundary00352 screenA102700Rows00320_00352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 320 screenA102700Rows00320_00352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows00352_00384 : List CellEndpoint := [
  ⟨4835542,5050742⟩,
  ⟨4834417,5049658⟩,
  ⟨4833294,5048577⟩,
  ⟨4832174,5047499⟩,
  ⟨4831058,5046423⟩,
  ⟨4829944,5045351⟩,
  ⟨4828833,5044281⟩,
  ⟨4827725,5043214⟩,
  ⟨4826620,5042150⟩,
  ⟨4825517,5041089⟩,
  ⟨4824417,5040030⟩,
  ⟨4823321,5038974⟩,
  ⟨4822227,5037921⟩,
  ⟨4821135,5036870⟩,
  ⟨4820047,5035822⟩,
  ⟨4818961,5034777⟩,
  ⟨4817878,5033734⟩,
  ⟨4816797,5032694⟩,
  ⟨4815720,5031657⟩,
  ⟨4814645,5030622⟩,
  ⟨4813572,5029590⟩,
  ⟨4812503,5028560⟩,
  ⟨4811436,5027533⟩,
  ⟨4810371,5026509⟩,
  ⟨4809309,5025487⟩,
  ⟨4808250,5024467⟩,
  ⟨4807194,5023450⟩,
  ⟨4806139,5022436⟩,
  ⟨4805088,5021424⟩,
  ⟨4804039,5020414⟩,
  ⟨4802992,5019407⟩,
  ⟨4801949,5018403⟩
]

theorem screenA102700Block00352_00384 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00352 screenA102700Boundary00384 screenA102700Rows00352_00384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 352 screenA102700Rows00352_00384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows00384_00416 : List CellEndpoint := [
  ⟨4800907,5017401⟩,
  ⟨4799868,5016401⟩,
  ⟨4798832,5015403⟩,
  ⟨4797798,5014409⟩,
  ⟨4796766,5013416⟩,
  ⟨4795737,5012426⟩,
  ⟨4794710,5011438⟩,
  ⟨4793686,5010452⟩,
  ⟨4792664,5009469⟩,
  ⟨4791645,5008488⟩,
  ⟨4790628,5007510⟩,
  ⟨4789613,5006534⟩,
  ⟨4788601,5005560⟩,
  ⟨4787591,5004588⟩,
  ⟨4786583,5003619⟩,
  ⟨4785578,5002652⟩,
  ⟨4784575,5001687⟩,
  ⟨4783574,5000724⟩,
  ⟨4782576,4999764⟩,
  ⟨4781580,4998806⟩,
  ⟨4780586,4997850⟩,
  ⟨4779594,4996896⟩,
  ⟨4778605,4995944⟩,
  ⟨4777618,4994995⟩,
  ⟨4776633,4994048⟩,
  ⟨4775650,4993103⟩,
  ⟨4774670,4992160⟩,
  ⟨4773692,4991219⟩,
  ⟨4772716,4990280⟩,
  ⟨4771742,4989343⟩,
  ⟨4770770,4988409⟩,
  ⟨4769801,4987476⟩
]

theorem screenA102700Block00384_00416 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00384 screenA102700Boundary00416 screenA102700Rows00384_00416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 384 screenA102700Rows00384_00416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows00416_00448 : List CellEndpoint := [
  ⟨4768833,4986546⟩,
  ⟨4767868,4985618⟩,
  ⟨4766905,4984692⟩,
  ⟨4765944,4983768⟩,
  ⟨4764985,4982845⟩,
  ⟨4764028,4981925⟩,
  ⟨4763073,4981007⟩,
  ⟨4762120,4980091⟩,
  ⟨4761170,4979177⟩,
  ⟨4760221,4978265⟩,
  ⟨4759275,4977355⟩,
  ⟨4758330,4976447⟩,
  ⟨4757388,4975541⟩,
  ⟨4756448,4974637⟩,
  ⟨4755509,4973735⟩,
  ⟨4754573,4972835⟩,
  ⟨4753638,4971936⟩,
  ⟨4752706,4971040⟩,
  ⟨4751776,4970145⟩,
  ⟨4750847,4969253⟩,
  ⟨4749921,4968362⟩,
  ⟨4748996,4967474⟩,
  ⟨4748073,4966587⟩,
  ⟨4747153,4965702⟩,
  ⟨4746234,4964819⟩,
  ⟨4745317,4963937⟩,
  ⟨4744402,4963058⟩,
  ⟨4743489,4962180⟩,
  ⟨4742578,4961305⟩,
  ⟨4741669,4960431⟩,
  ⟨4740762,4959559⟩,
  ⟨4739856,4958688⟩
]

theorem screenA102700Block00416_00448 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00416 screenA102700Boundary00448 screenA102700Rows00416_00448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 416 screenA102700Rows00416_00448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows00448_00480 : List CellEndpoint := [
  ⟨4738952,4957820⟩,
  ⟨4738051,4956953⟩,
  ⟨4737151,4956088⟩,
  ⟨4736253,4955225⟩,
  ⟨4735356,4954364⟩,
  ⟨4734462,4953504⟩,
  ⟨4733569,4952646⟩,
  ⟨4732678,4951790⟩,
  ⟨4731789,4950936⟩,
  ⟨4730902,4950083⟩,
  ⟨4730017,4949233⟩,
  ⟨4729133,4948383⟩,
  ⟨4728251,4947536⟩,
  ⟨4727371,4946690⟩,
  ⟨4726492,4945846⟩,
  ⟨4725616,4945004⟩,
  ⟨4724741,4944163⟩,
  ⟨4723867,4943324⟩,
  ⟨4722996,4942487⟩,
  ⟨4722126,4941651⟩,
  ⟨4721258,4940817⟩,
  ⟨4720392,4939985⟩,
  ⟨4719527,4939154⟩,
  ⟨4718664,4938325⟩,
  ⟨4717803,4937498⟩,
  ⟨4716943,4936672⟩,
  ⟨4716085,4935848⟩,
  ⟨4715229,4935025⟩,
  ⟨4714374,4934204⟩,
  ⟨4713521,4933385⟩,
  ⟨4712670,4932567⟩,
  ⟨4711820,4931751⟩
]

theorem screenA102700Block00448_00480 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00448 screenA102700Boundary00480 screenA102700Rows00448_00480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 448 screenA102700Rows00448_00480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows00480_00512 : List CellEndpoint := [
  ⟨4710972,4930936⟩,
  ⟨4710125,4930123⟩,
  ⟨4709281,4929312⟩,
  ⟨4708437,4928502⟩,
  ⟨4707596,4927693⟩,
  ⟨4706756,4926887⟩,
  ⟨4705917,4926081⟩,
  ⟨4705080,4925278⟩,
  ⟨4704245,4924475⟩,
  ⟨4703411,4923675⟩,
  ⟨4702579,4922875⟩,
  ⟨4701748,4922078⟩,
  ⟨4700919,4921281⟩,
  ⟨4700092,4920487⟩,
  ⟨4699266,4919694⟩,
  ⟨4698441,4918902⟩,
  ⟨4697618,4918112⟩,
  ⟨4696797,4917323⟩,
  ⟨4695977,4916536⟩,
  ⟨4695159,4915750⟩,
  ⟨4694342,4914965⟩,
  ⟨4693526,4914182⟩,
  ⟨4692712,4913401⟩,
  ⟨4691900,4912621⟩,
  ⟨4691089,4911842⟩,
  ⟨4690280,4911065⟩,
  ⟨4689472,4910289⟩,
  ⟨4688665,4909515⟩,
  ⟨4687860,4908742⟩,
  ⟨4687057,4907970⟩,
  ⟨4686254,4907200⟩,
  ⟨4685454,4906432⟩
]

theorem screenA102700Block00480_00512 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00480 screenA102700Boundary00512 screenA102700Rows00480_00512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 480 screenA102700Rows00480_00512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows00000_00064 : List CellEndpoint := screenA102700Rows00000_00032++screenA102700Rows00032_00064
theorem screenA102700Block00000_00064 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00000 screenA102700Boundary00064 screenA102700Rows00000_00064 :=
  screenA102700Block00000_00032.append screenA102700Block00032_00064

def screenA102700Rows00064_00128 : List CellEndpoint := screenA102700Rows00064_00096++screenA102700Rows00096_00128
theorem screenA102700Block00064_00128 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00064 screenA102700Boundary00128 screenA102700Rows00064_00128 :=
  screenA102700Block00064_00096.append screenA102700Block00096_00128

def screenA102700Rows00000_00128 : List CellEndpoint := screenA102700Rows00000_00064++screenA102700Rows00064_00128
theorem screenA102700Block00000_00128 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00000 screenA102700Boundary00128 screenA102700Rows00000_00128 :=
  screenA102700Block00000_00064.append screenA102700Block00064_00128

def screenA102700Rows00128_00192 : List CellEndpoint := screenA102700Rows00128_00160++screenA102700Rows00160_00192
theorem screenA102700Block00128_00192 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00128 screenA102700Boundary00192 screenA102700Rows00128_00192 :=
  screenA102700Block00128_00160.append screenA102700Block00160_00192

def screenA102700Rows00192_00256 : List CellEndpoint := screenA102700Rows00192_00224++screenA102700Rows00224_00256
theorem screenA102700Block00192_00256 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00192 screenA102700Boundary00256 screenA102700Rows00192_00256 :=
  screenA102700Block00192_00224.append screenA102700Block00224_00256

def screenA102700Rows00128_00256 : List CellEndpoint := screenA102700Rows00128_00192++screenA102700Rows00192_00256
theorem screenA102700Block00128_00256 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00128 screenA102700Boundary00256 screenA102700Rows00128_00256 :=
  screenA102700Block00128_00192.append screenA102700Block00192_00256

def screenA102700Rows00000_00256 : List CellEndpoint := screenA102700Rows00000_00128++screenA102700Rows00128_00256
theorem screenA102700Block00000_00256 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00000 screenA102700Boundary00256 screenA102700Rows00000_00256 :=
  screenA102700Block00000_00128.append screenA102700Block00128_00256

def screenA102700Rows00256_00320 : List CellEndpoint := screenA102700Rows00256_00288++screenA102700Rows00288_00320
theorem screenA102700Block00256_00320 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00256 screenA102700Boundary00320 screenA102700Rows00256_00320 :=
  screenA102700Block00256_00288.append screenA102700Block00288_00320

def screenA102700Rows00320_00384 : List CellEndpoint := screenA102700Rows00320_00352++screenA102700Rows00352_00384
theorem screenA102700Block00320_00384 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00320 screenA102700Boundary00384 screenA102700Rows00320_00384 :=
  screenA102700Block00320_00352.append screenA102700Block00352_00384

def screenA102700Rows00256_00384 : List CellEndpoint := screenA102700Rows00256_00320++screenA102700Rows00320_00384
theorem screenA102700Block00256_00384 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00256 screenA102700Boundary00384 screenA102700Rows00256_00384 :=
  screenA102700Block00256_00320.append screenA102700Block00320_00384

def screenA102700Rows00384_00448 : List CellEndpoint := screenA102700Rows00384_00416++screenA102700Rows00416_00448
theorem screenA102700Block00384_00448 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00384 screenA102700Boundary00448 screenA102700Rows00384_00448 :=
  screenA102700Block00384_00416.append screenA102700Block00416_00448

def screenA102700Rows00448_00512 : List CellEndpoint := screenA102700Rows00448_00480++screenA102700Rows00480_00512
theorem screenA102700Block00448_00512 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00448 screenA102700Boundary00512 screenA102700Rows00448_00512 :=
  screenA102700Block00448_00480.append screenA102700Block00480_00512

def screenA102700Rows00384_00512 : List CellEndpoint := screenA102700Rows00384_00448++screenA102700Rows00448_00512
theorem screenA102700Block00384_00512 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00384 screenA102700Boundary00512 screenA102700Rows00384_00512 :=
  screenA102700Block00384_00448.append screenA102700Block00448_00512

def screenA102700Rows00256_00512 : List CellEndpoint := screenA102700Rows00256_00384++screenA102700Rows00384_00512
theorem screenA102700Block00256_00512 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00256 screenA102700Boundary00512 screenA102700Rows00256_00512 :=
  screenA102700Block00256_00384.append screenA102700Block00384_00512

def screenA102700Rows00000_00512 : List CellEndpoint := screenA102700Rows00000_00256++screenA102700Rows00256_00512
theorem screenA102700Block00000_00512 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00000 screenA102700Boundary00512 screenA102700Rows00000_00512 :=
  screenA102700Block00000_00256.append screenA102700Block00256_00512

end V8.RealModel.ScreenGrid
