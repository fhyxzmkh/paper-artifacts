import V8Math.ScreenA130300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA130300Rows00000_00032 : List CellEndpoint := [
  ⟨6833896,8000000⟩,
  ⟨6632274,6989710⟩,
  ⟨6511559,6792533⟩,
  ⟨6424594,6674599⟩,
  ⟨6356355,6589696⟩,
  ⟨6300076,6523111⟩,
  ⟨6252116,6468220⟩,
  ⟨6210285,6421461⟩,
  ⟨6173163,6380691⟩,
  ⟨6139775,6344521⟩,
  ⟨6109422,6311998⟩,
  ⟨6081586,6282440⟩,
  ⟨6055872,6255338⟩,
  ⟨6031971,6230308⟩,
  ⟨6009639,6207048⟩,
  ⟨5988677,6185318⟩,
  ⟨5968923,6164925⟩,
  ⟨5950240,6145710⟩,
  ⟨5932517,6127541⟩,
  ⟨5915657,6110308⟩,
  ⟨5899576,6093915⟩,
  ⟨5884205,6078284⟩,
  ⟨5869482,6063344⟩,
  ⟨5855353,6049035⟩,
  ⟨5841770,6035306⟩,
  ⟨5828692,6022108⟩,
  ⟨5816080,6009403⟩,
  ⟨5803903,5997153⟩,
  ⟨5792131,5985326⟩,
  ⟨5780736,5973893⟩,
  ⟨5769694,5962828⟩,
  ⟨5758984,5952107⟩
]

theorem screenA130300Block00000_00032 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00000 screenA130300Boundary00032 screenA130300Rows00000_00032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 0 screenA130300Rows00000_00032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows00032_00064 : List CellEndpoint := [
  ⟨5748585,5941709⟩,
  ⟨5738480,5931614⟩,
  ⟨5728651,5921805⟩,
  ⟨5719084,5912266⟩,
  ⟨5709765,5902982⟩,
  ⟨5700681,5893938⟩,
  ⟨5691819,5885123⟩,
  ⟨5683169,5876525⟩,
  ⟨5674720,5868133⟩,
  ⟨5666464,5859938⟩,
  ⟨5658391,5851929⟩,
  ⟨5650493,5844099⟩,
  ⟨5642763,5836439⟩,
  ⟨5635192,5828943⟩,
  ⟨5627775,5821602⟩,
  ⟨5620506,5814410⟩,
  ⟨5613378,5807362⟩,
  ⟨5606385,5800451⟩,
  ⟨5599523,5793672⟩,
  ⟨5592786,5787020⟩,
  ⟨5586170,5780491⟩,
  ⟨5579671,5774078⟩,
  ⟨5573284,5767780⟩,
  ⟨5567005,5761590⟩,
  ⟨5560831,5755506⟩,
  ⟨5554758,5749523⟩,
  ⟨5548783,5743639⟩,
  ⟨5542902,5737850⟩,
  ⟨5537113,5732153⟩,
  ⟨5531412,5726544⟩,
  ⟨5525798,5721022⟩,
  ⟨5520266,5715584⟩
]

theorem screenA130300Block00032_00064 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00032 screenA130300Boundary00064 screenA130300Rows00032_00064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 32 screenA130300Rows00032_00064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows00064_00096 : List CellEndpoint := [
  ⟨5514815,5710226⟩,
  ⟨5509442,5704946⟩,
  ⟨5504145,5699743⟩,
  ⟨5498922,5694613⟩,
  ⟨5493770,5689555⟩,
  ⟨5488689,5684567⟩,
  ⟨5483675,5679647⟩,
  ⟨5478727,5674792⟩,
  ⟨5473843,5670002⟩,
  ⟨5469021,5665274⟩,
  ⟨5464260,5660606⟩,
  ⟨5459559,5655998⟩,
  ⟨5454915,5651447⟩,
  ⟨5450327,5646952⟩,
  ⟨5445794,5642512⟩,
  ⟨5441315,5638125⟩,
  ⟨5436888,5633790⟩,
  ⟨5432512,5629506⟩,
  ⟨5428186,5625272⟩,
  ⟨5423909,5621086⟩,
  ⟨5419679,5616947⟩,
  ⟨5415495,5612854⟩,
  ⟨5411357,5608806⟩,
  ⟨5407263,5604803⟩,
  ⟨5403212,5600842⟩,
  ⟨5399204,5596924⟩,
  ⟨5395238,5593047⟩,
  ⟨5391312,5589210⟩,
  ⟨5387426,5585413⟩,
  ⟨5383579,5581654⟩,
  ⟨5379770,5577934⟩,
  ⟨5375998,5574250⟩
]

theorem screenA130300Block00064_00096 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00064 screenA130300Boundary00096 screenA130300Rows00064_00096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 64 screenA130300Rows00064_00096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows00096_00128 : List CellEndpoint := [
  ⟨5372263,5570603⟩,
  ⟨5368564,5566991⟩,
  ⟨5364900,5563414⟩,
  ⟨5361271,5559871⟩,
  ⟨5357675,5556362⟩,
  ⟨5354113,5552886⟩,
  ⟨5350583,5549441⟩,
  ⟨5347086,5546029⟩,
  ⟨5343619,5542647⟩,
  ⟨5340183,5539296⟩,
  ⟨5336778,5535975⟩,
  ⟨5333402,5532683⟩,
  ⟨5330056,5529420⟩,
  ⟨5326737,5526185⟩,
  ⟨5323448,5522978⟩,
  ⟨5320185,5519799⟩,
  ⟨5316950,5516646⟩,
  ⟨5313742,5513519⟩,
  ⟨5310559,5510418⟩,
  ⟨5307403,5507343⟩,
  ⟨5304272,5504293⟩,
  ⟨5301165,5501267⟩,
  ⟨5298084,5498266⟩,
  ⟨5295026,5495288⟩,
  ⟨5291992,5492334⟩,
  ⟨5288982,5489403⟩,
  ⟨5285994,5486495⟩,
  ⟨5283030,5483609⟩,
  ⟨5280087,5480744⟩,
  ⟨5277166,5477902⟩,
  ⟨5274267,5475080⟩,
  ⟨5271389,5472280⟩
]

theorem screenA130300Block00096_00128 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00096 screenA130300Boundary00128 screenA130300Rows00096_00128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 96 screenA130300Rows00096_00128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows00128_00160 : List CellEndpoint := [
  ⟨5268533,5469500⟩,
  ⟨5265696,5466741⟩,
  ⟨5262880,5464001⟩,
  ⟨5260084,5461282⟩,
  ⟨5257308,5458582⟩,
  ⟨5254552,5455900⟩,
  ⟨5251814,5453238⟩,
  ⟨5249095,5450594⟩,
  ⟨5246395,5447969⟩,
  ⟨5243713,5445362⟩,
  ⟨5241050,5442772⟩,
  ⟨5238404,5440200⟩,
  ⟨5235776,5437645⟩,
  ⟨5233165,5435108⟩,
  ⟨5230571,5432587⟩,
  ⟨5227994,5430083⟩,
  ⟨5225434,5427595⟩,
  ⟨5222890,5425123⟩,
  ⟨5220362,5422668⟩,
  ⟨5217851,5420228⟩,
  ⟨5215355,5417803⟩,
  ⟨5212875,5415394⟩,
  ⟨5210410,5413000⟩,
  ⟨5207960,5410621⟩,
  ⟨5205526,5408257⟩,
  ⟨5203106,5405907⟩,
  ⟨5200700,5403571⟩,
  ⟨5198310,5401250⟩,
  ⟨5195933,5398943⟩,
  ⟨5193571,5396649⟩,
  ⟨5191222,5394369⟩,
  ⟨5188887,5392103⟩
]

theorem screenA130300Block00128_00160 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00128 screenA130300Boundary00160 screenA130300Rows00128_00160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 128 screenA130300Rows00128_00160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows00160_00192 : List CellEndpoint := [
  ⟨5186566,5389850⟩,
  ⟨5184258,5387610⟩,
  ⟨5181964,5385383⟩,
  ⟨5179682,5383169⟩,
  ⟨5177414,5380968⟩,
  ⟨5175158,5378779⟩,
  ⟨5172915,5376602⟩,
  ⟨5170684,5374438⟩,
  ⟨5168466,5372286⟩,
  ⟨5166260,5370146⟩,
  ⟨5164066,5368018⟩,
  ⟨5161883,5365901⟩,
  ⟨5159713,5363796⟩,
  ⟨5157554,5361703⟩,
  ⟨5155407,5359621⟩,
  ⟨5153272,5357550⟩,
  ⟨5151147,5355490⟩,
  ⟨5149034,5353440⟩,
  ⟨5146932,5351402⟩,
  ⟨5144840,5349375⟩,
  ⟨5142760,5347358⟩,
  ⟨5140690,5345351⟩,
  ⟨5138631,5343355⟩,
  ⟨5136582,5341369⟩,
  ⟨5134543,5339393⟩,
  ⟨5132515,5337427⟩,
  ⟨5130497,5335472⟩,
  ⟨5128489,5333526⟩,
  ⟨5126491,5331589⟩,
  ⟨5124502,5329663⟩,
  ⟨5122524,5327745⟩,
  ⟨5120555,5325838⟩
]

theorem screenA130300Block00160_00192 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00160 screenA130300Boundary00192 screenA130300Rows00160_00192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 160 screenA130300Rows00160_00192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows00192_00224 : List CellEndpoint := [
  ⟨5118595,5323939⟩,
  ⟨5116645,5322050⟩,
  ⟨5114704,5320170⟩,
  ⟨5112773,5318299⟩,
  ⟨5110851,5316437⟩,
  ⟨5108937,5314584⟩,
  ⟨5107033,5312739⟩,
  ⟨5105138,5310903⟩,
  ⟨5103251,5309076⟩,
  ⟨5101373,5307258⟩,
  ⟨5099504,5305448⟩,
  ⟨5097643,5303646⟩,
  ⟨5095791,5301852⟩,
  ⟨5093947,5300067⟩,
  ⟨5092112,5298290⟩,
  ⟨5090284,5296521⟩,
  ⟨5088465,5294760⟩,
  ⟨5086654,5293006⟩,
  ⟨5084851,5291261⟩,
  ⟨5083056,5289523⟩,
  ⟨5081269,5287793⟩,
  ⟨5079489,5286071⟩,
  ⟨5077718,5284356⟩,
  ⟨5075953,5282649⟩,
  ⟨5074197,5280949⟩,
  ⟨5072448,5279256⟩,
  ⟨5070706,5277571⟩,
  ⟨5068972,5275893⟩,
  ⟨5067245,5274222⟩,
  ⟨5065526,5272558⟩,
  ⟨5063813,5270901⟩,
  ⟨5062108,5269251⟩
]

theorem screenA130300Block00192_00224 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00192 screenA130300Boundary00224 screenA130300Rows00192_00224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 192 screenA130300Rows00192_00224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows00224_00256 : List CellEndpoint := [
  ⟨5060410,5267608⟩,
  ⟨5058718,5265972⟩,
  ⟨5057034,5264343⟩,
  ⟨5055357,5262720⟩,
  ⟨5053686,5261104⟩,
  ⟨5052022,5259495⟩,
  ⟨5050365,5257892⟩,
  ⟨5048714,5256296⟩,
  ⟨5047071,5254706⟩,
  ⟨5045433,5253122⟩,
  ⟨5043802,5251545⟩,
  ⟨5042178,5249974⟩,
  ⟨5040560,5248410⟩,
  ⟨5038948,5246851⟩,
  ⟨5037343,5245299⟩,
  ⟨5035744,5243753⟩,
  ⟨5034151,5242213⟩,
  ⟨5032564,5240678⟩,
  ⟨5030983,5239150⟩,
  ⟨5029408,5237628⟩,
  ⟨5027839,5236111⟩,
  ⟨5026277,5234600⟩,
  ⟨5024720,5233095⟩,
  ⟨5023168,5231596⟩,
  ⟨5021623,5230102⟩,
  ⟨5020084,5228614⟩,
  ⟨5018550,5227132⟩,
  ⟨5017022,5225655⟩,
  ⟨5015499,5224183⟩,
  ⟨5013982,5222717⟩,
  ⟨5012471,5221257⟩,
  ⟨5010965,5219802⟩
]

theorem screenA130300Block00224_00256 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00224 screenA130300Boundary00256 screenA130300Rows00224_00256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 224 screenA130300Rows00224_00256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows00256_00288 : List CellEndpoint := [
  ⟨5009464,5218352⟩,
  ⟨5007969,5216907⟩,
  ⟨5006479,5215468⟩,
  ⟨5004995,5214033⟩,
  ⟨5003516,5212604⟩,
  ⟨5002042,5211180⟩,
  ⟨5000573,5209761⟩,
  ⟨4999110,5208348⟩,
  ⟨4997651,5206939⟩,
  ⟨4996198,5205535⟩,
  ⟨4994750,5204136⟩,
  ⟨4993307,5202742⟩,
  ⟨4991868,5201353⟩,
  ⟨4990435,5199968⟩,
  ⟨4989007,5198589⟩,
  ⟨4987584,5197214⟩,
  ⟨4986165,5195844⟩,
  ⟨4984751,5194479⟩,
  ⟨4983342,5193118⟩,
  ⟨4981938,5191762⟩,
  ⟨4980538,5190410⟩,
  ⟨4979144,5189064⟩,
  ⟨4977753,5187721⟩,
  ⟨4976368,5186383⟩,
  ⟨4974987,5185050⟩,
  ⟨4973610,5183721⟩,
  ⟨4972238,5182396⟩,
  ⟨4970871,5181076⟩,
  ⟨4969508,5179760⟩,
  ⟨4968149,5178449⟩,
  ⟨4966795,5177141⟩,
  ⟨4965445,5175838⟩
]

theorem screenA130300Block00256_00288 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00256 screenA130300Boundary00288 screenA130300Rows00256_00288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 256 screenA130300Rows00256_00288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows00288_00320 : List CellEndpoint := [
  ⟨4964100,5174539⟩,
  ⟨4962759,5173245⟩,
  ⟨4961422,5171954⟩,
  ⟨4960089,5170668⟩,
  ⟨4958761,5169386⟩,
  ⟨4957437,5168108⟩,
  ⟨4956117,5166834⟩,
  ⟨4954801,5165564⟩,
  ⟨4953489,5164298⟩,
  ⟨4952181,5163036⟩,
  ⟨4950878,5161778⟩,
  ⟨4949578,5160524⟩,
  ⟨4948282,5159273⟩,
  ⟨4946991,5158027⟩,
  ⟨4945703,5156785⟩,
  ⟨4944420,5155546⟩,
  ⟨4943140,5154311⟩,
  ⟨4941864,5153080⟩,
  ⟨4940592,5151853⟩,
  ⟨4939323,5150629⟩,
  ⟨4938059,5149409⟩,
  ⟨4936798,5148193⟩,
  ⟨4935542,5146981⟩,
  ⟨4934288,5145772⟩,
  ⟨4933039,5144566⟩,
  ⟨4931793,5143365⟩,
  ⟨4930551,5142167⟩,
  ⟨4929313,5140972⟩,
  ⟨4928078,5139781⟩,
  ⟨4926847,5138593⟩,
  ⟨4925619,5137409⟩,
  ⟨4924395,5136229⟩
]

theorem screenA130300Block00288_00320 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00288 screenA130300Boundary00320 screenA130300Rows00288_00320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 288 screenA130300Rows00288_00320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows00320_00352 : List CellEndpoint := [
  ⟨4923175,5135052⟩,
  ⟨4921958,5133878⟩,
  ⟨4920744,5132708⟩,
  ⟨4919534,5131541⟩,
  ⟨4918328,5130377⟩,
  ⟨4917124,5129217⟩,
  ⟨4915925,5128060⟩,
  ⟨4914728,5126906⟩,
  ⟨4913535,5125756⟩,
  ⟨4912346,5124609⟩,
  ⟨4911159,5123465⟩,
  ⟨4909976,5122325⟩,
  ⟨4908797,5121187⟩,
  ⟨4907620,5120053⟩,
  ⟨4906447,5118922⟩,
  ⟨4905277,5117794⟩,
  ⟨4904111,5116669⟩,
  ⟨4902947,5115548⟩,
  ⟨4901787,5114429⟩,
  ⟨4900630,5113314⟩,
  ⟨4899476,5112201⟩,
  ⟨4898325,5111092⟩,
  ⟨4897177,5109985⟩,
  ⟨4896032,5108882⟩,
  ⟨4894891,5107782⟩,
  ⟨4893752,5106684⟩,
  ⟨4892617,5105590⟩,
  ⟨4891484,5104498⟩,
  ⟨4890355,5103410⟩,
  ⟨4889228,5102324⟩,
  ⟨4888105,5101241⟩,
  ⟨4886984,5100161⟩
]

theorem screenA130300Block00320_00352 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00320 screenA130300Boundary00352 screenA130300Rows00320_00352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 320 screenA130300Rows00320_00352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows00352_00384 : List CellEndpoint := [
  ⟨4885867,5099084⟩,
  ⟨4884752,5098010⟩,
  ⟨4883640,5096939⟩,
  ⟨4882531,5095870⟩,
  ⟨4881425,5094804⟩,
  ⟨4880322,5093742⟩,
  ⟨4879222,5092681⟩,
  ⟨4878124,5091624⟩,
  ⟨4877030,5090569⟩,
  ⟨4875938,5089517⟩,
  ⟨4874849,5088468⟩,
  ⟨4873763,5087421⟩,
  ⟨4872679,5086377⟩,
  ⟨4871598,5085336⟩,
  ⟨4870520,5084297⟩,
  ⟨4869445,5083262⟩,
  ⟨4868372,5082228⟩,
  ⟨4867302,5081197⟩,
  ⟨4866235,5080169⟩,
  ⟨4865170,5079144⟩,
  ⟨4864108,5078121⟩,
  ⟨4863049,5077100⟩,
  ⟨4861992,5076082⟩,
  ⟨4860938,5075067⟩,
  ⟨4859886,5074054⟩,
  ⟨4858837,5073044⟩,
  ⟨4857791,5072036⟩,
  ⟨4856747,5071031⟩,
  ⟨4855706,5070028⟩,
  ⟨4854667,5069027⟩,
  ⟨4853631,5068029⟩,
  ⟨4852597,5067034⟩
]

theorem screenA130300Block00352_00384 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00352 screenA130300Boundary00384 screenA130300Rows00352_00384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 352 screenA130300Rows00352_00384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows00384_00416 : List CellEndpoint := [
  ⟨4851566,5066040⟩,
  ⟨4850537,5065050⟩,
  ⟨4849510,5064061⟩,
  ⟨4848486,5063075⟩,
  ⟨4847465,5062092⟩,
  ⟨4846446,5061110⟩,
  ⟨4845429,5060131⟩,
  ⟨4844415,5059155⟩,
  ⟨4843403,5058180⟩,
  ⟨4842393,5057208⟩,
  ⟨4841386,5056239⟩,
  ⟨4840381,5055271⟩,
  ⟨4839379,5054306⟩,
  ⟨4838379,5053343⟩,
  ⟨4837381,5052383⟩,
  ⟨4836386,5051424⟩,
  ⟨4835392,5050468⟩,
  ⟨4834401,5049514⟩,
  ⟨4833413,5048562⟩,
  ⟨4832426,5047613⟩,
  ⟨4831442,5046665⟩,
  ⟨4830460,5045720⟩,
  ⟨4829481,5044777⟩,
  ⟨4828503,5043836⟩,
  ⟨4827528,5042898⟩,
  ⟨4826555,5041961⟩,
  ⟨4825584,5041027⟩,
  ⟨4824615,5040094⟩,
  ⟨4823649,5039164⟩,
  ⟨4822685,5038236⟩,
  ⟨4821722,5037310⟩,
  ⟨4820762,5036386⟩
]

theorem screenA130300Block00384_00416 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00384 screenA130300Boundary00416 screenA130300Rows00384_00416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 384 screenA130300Rows00384_00416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows00416_00448 : List CellEndpoint := [
  ⟨4819804,5035464⟩,
  ⟨4818849,5034544⟩,
  ⟨4817895,5033626⟩,
  ⟨4816943,5032711⟩,
  ⟨4815994,5031797⟩,
  ⟨4815046,5030885⟩,
  ⟨4814101,5029976⟩,
  ⟨4813158,5029068⟩,
  ⟨4812217,5028162⟩,
  ⟨4811277,5027258⟩,
  ⟨4810340,5026357⟩,
  ⟨4809405,5025457⟩,
  ⟨4808472,5024559⟩,
  ⟨4807541,5023663⟩,
  ⟨4806612,5022769⟩,
  ⟨4805684,5021877⟩,
  ⟨4804759,5020987⟩,
  ⟨4803836,5020099⟩,
  ⟨4802915,5019213⟩,
  ⟨4801996,5018328⟩,
  ⟨4801078,5017446⟩,
  ⟨4800163,5016565⟩,
  ⟨4799249,5015686⟩,
  ⟨4798338,5014809⟩,
  ⟨4797428,5013934⟩,
  ⟨4796520,5013061⟩,
  ⟨4795614,5012190⟩,
  ⟨4794710,5011320⟩,
  ⟨4793808,5010452⟩,
  ⟨4792908,5009587⟩,
  ⟨4792010,5008722⟩,
  ⟨4791113,5007860⟩
]

theorem screenA130300Block00416_00448 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00416 screenA130300Boundary00448 screenA130300Rows00416_00448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 416 screenA130300Rows00416_00448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows00448_00480 : List CellEndpoint := [
  ⟨4790219,5007000⟩,
  ⟨4789326,5006141⟩,
  ⟨4788435,5005284⟩,
  ⟨4787546,5004429⟩,
  ⟨4786658,5003575⟩,
  ⟨4785773,5002724⟩,
  ⟨4784889,5001874⟩,
  ⟨4784007,5001025⟩,
  ⟨4783127,5000179⟩,
  ⟨4782248,4999334⟩,
  ⟨4781371,4998491⟩,
  ⟨4780497,4997650⟩,
  ⟨4779623,4996810⟩,
  ⟨4778752,4995972⟩,
  ⟨4777882,4995136⟩,
  ⟨4777014,4994301⟩,
  ⟨4776148,4993468⟩,
  ⟨4775284,4992637⟩,
  ⟨4774421,4991808⟩,
  ⟨4773560,4990980⟩,
  ⟨4772700,4990153⟩,
  ⟨4771843,4989329⟩,
  ⟨4770987,4988506⟩,
  ⟨4770132,4987684⟩,
  ⟨4769280,4986864⟩,
  ⟨4768429,4986046⟩,
  ⟨4767579,4985230⟩,
  ⟨4766731,4984415⟩,
  ⟨4765885,4983601⟩,
  ⟨4765041,4982789⟩,
  ⟨4764198,4981979⟩,
  ⟨4763357,4981171⟩
]

theorem screenA130300Block00448_00480 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00448 screenA130300Boundary00480 screenA130300Rows00448_00480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 448 screenA130300Rows00448_00480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows00480_00512 : List CellEndpoint := [
  ⟨4762517,4980363⟩,
  ⟨4761679,4979558⟩,
  ⟨4760843,4978754⟩,
  ⟨4760008,4977951⟩,
  ⟨4759175,4977151⟩,
  ⟨4758343,4976351⟩,
  ⟨4757513,4975553⟩,
  ⟨4756685,4974757⟩,
  ⟨4755858,4973962⟩,
  ⟨4755032,4973169⟩,
  ⟨4754209,4972377⟩,
  ⟨4753386,4971587⟩,
  ⟨4752566,4970798⟩,
  ⟨4751746,4970011⟩,
  ⟨4750929,4969225⟩,
  ⟨4750112,4968440⟩,
  ⟨4749298,4967658⟩,
  ⟨4748485,4966876⟩,
  ⟨4747673,4966096⟩,
  ⟨4746863,4965318⟩,
  ⟨4746054,4964541⟩,
  ⟨4745247,4963765⟩,
  ⟨4744441,4962991⟩,
  ⟨4743637,4962218⟩,
  ⟨4742835,4961447⟩,
  ⟨4742033,4960677⟩,
  ⟨4741233,4959908⟩,
  ⟨4740435,4959141⟩,
  ⟨4739638,4958375⟩,
  ⟨4738843,4957611⟩,
  ⟨4738049,4956848⟩,
  ⟨4737256,4956086⟩
]

theorem screenA130300Block00480_00512 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00480 screenA130300Boundary00512 screenA130300Rows00480_00512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 480 screenA130300Rows00480_00512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows00000_00064 : List CellEndpoint := screenA130300Rows00000_00032++screenA130300Rows00032_00064
theorem screenA130300Block00000_00064 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00000 screenA130300Boundary00064 screenA130300Rows00000_00064 :=
  screenA130300Block00000_00032.append screenA130300Block00032_00064

def screenA130300Rows00064_00128 : List CellEndpoint := screenA130300Rows00064_00096++screenA130300Rows00096_00128
theorem screenA130300Block00064_00128 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00064 screenA130300Boundary00128 screenA130300Rows00064_00128 :=
  screenA130300Block00064_00096.append screenA130300Block00096_00128

def screenA130300Rows00000_00128 : List CellEndpoint := screenA130300Rows00000_00064++screenA130300Rows00064_00128
theorem screenA130300Block00000_00128 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00000 screenA130300Boundary00128 screenA130300Rows00000_00128 :=
  screenA130300Block00000_00064.append screenA130300Block00064_00128

def screenA130300Rows00128_00192 : List CellEndpoint := screenA130300Rows00128_00160++screenA130300Rows00160_00192
theorem screenA130300Block00128_00192 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00128 screenA130300Boundary00192 screenA130300Rows00128_00192 :=
  screenA130300Block00128_00160.append screenA130300Block00160_00192

def screenA130300Rows00192_00256 : List CellEndpoint := screenA130300Rows00192_00224++screenA130300Rows00224_00256
theorem screenA130300Block00192_00256 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00192 screenA130300Boundary00256 screenA130300Rows00192_00256 :=
  screenA130300Block00192_00224.append screenA130300Block00224_00256

def screenA130300Rows00128_00256 : List CellEndpoint := screenA130300Rows00128_00192++screenA130300Rows00192_00256
theorem screenA130300Block00128_00256 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00128 screenA130300Boundary00256 screenA130300Rows00128_00256 :=
  screenA130300Block00128_00192.append screenA130300Block00192_00256

def screenA130300Rows00000_00256 : List CellEndpoint := screenA130300Rows00000_00128++screenA130300Rows00128_00256
theorem screenA130300Block00000_00256 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00000 screenA130300Boundary00256 screenA130300Rows00000_00256 :=
  screenA130300Block00000_00128.append screenA130300Block00128_00256

def screenA130300Rows00256_00320 : List CellEndpoint := screenA130300Rows00256_00288++screenA130300Rows00288_00320
theorem screenA130300Block00256_00320 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00256 screenA130300Boundary00320 screenA130300Rows00256_00320 :=
  screenA130300Block00256_00288.append screenA130300Block00288_00320

def screenA130300Rows00320_00384 : List CellEndpoint := screenA130300Rows00320_00352++screenA130300Rows00352_00384
theorem screenA130300Block00320_00384 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00320 screenA130300Boundary00384 screenA130300Rows00320_00384 :=
  screenA130300Block00320_00352.append screenA130300Block00352_00384

def screenA130300Rows00256_00384 : List CellEndpoint := screenA130300Rows00256_00320++screenA130300Rows00320_00384
theorem screenA130300Block00256_00384 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00256 screenA130300Boundary00384 screenA130300Rows00256_00384 :=
  screenA130300Block00256_00320.append screenA130300Block00320_00384

def screenA130300Rows00384_00448 : List CellEndpoint := screenA130300Rows00384_00416++screenA130300Rows00416_00448
theorem screenA130300Block00384_00448 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00384 screenA130300Boundary00448 screenA130300Rows00384_00448 :=
  screenA130300Block00384_00416.append screenA130300Block00416_00448

def screenA130300Rows00448_00512 : List CellEndpoint := screenA130300Rows00448_00480++screenA130300Rows00480_00512
theorem screenA130300Block00448_00512 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00448 screenA130300Boundary00512 screenA130300Rows00448_00512 :=
  screenA130300Block00448_00480.append screenA130300Block00480_00512

def screenA130300Rows00384_00512 : List CellEndpoint := screenA130300Rows00384_00448++screenA130300Rows00448_00512
theorem screenA130300Block00384_00512 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00384 screenA130300Boundary00512 screenA130300Rows00384_00512 :=
  screenA130300Block00384_00448.append screenA130300Block00448_00512

def screenA130300Rows00256_00512 : List CellEndpoint := screenA130300Rows00256_00384++screenA130300Rows00384_00512
theorem screenA130300Block00256_00512 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00256 screenA130300Boundary00512 screenA130300Rows00256_00512 :=
  screenA130300Block00256_00384.append screenA130300Block00384_00512

def screenA130300Rows00000_00512 : List CellEndpoint := screenA130300Rows00000_00256++screenA130300Rows00256_00512
theorem screenA130300Block00000_00512 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00000 screenA130300Boundary00512 screenA130300Rows00000_00512 :=
  screenA130300Block00000_00256.append screenA130300Block00256_00512

end V8.RealModel.ScreenGrid
