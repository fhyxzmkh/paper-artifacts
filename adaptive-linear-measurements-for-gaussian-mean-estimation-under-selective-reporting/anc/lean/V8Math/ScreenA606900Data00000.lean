import V8Math.ScreenA606900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA606900Rows00000_00032 : List CellEndpoint := [
  ⟨7062997,8000000⟩,
  ⟨6867843,7214042⟩,
  ⟨6751173,7022932⟩,
  ⟨6667206,6908781⟩,
  ⟨6601371,6826677⟩,
  ⟨6547108,6762333⟩,
  ⟨6500892,6709319⟩,
  ⟨6460601,6664182⟩,
  ⟨6424862,6624843⟩,
  ⟨6392730,6589958⟩,
  ⟨6363530,6558601⟩,
  ⟨6336760,6530110⟩,
  ⟨6312038,6503997⟩,
  ⟨6289066,6479885⟩,
  ⟨6267608,6457485⟩,
  ⟨6247471,6436563⟩,
  ⟨6228499,6416934⟩,
  ⟨6210561,6398442⟩,
  ⟨6193548,6380960⟩,
  ⟨6177366,6364382⟩,
  ⟨6161936,6348616⟩,
  ⟨6147190,6333585⟩,
  ⟨6133068,6319221⟩,
  ⟨6119518,6305467⟩,
  ⟨6106494,6292271⟩,
  ⟨6093956,6279589⟩,
  ⟨6081868,6267381⟩,
  ⟨6070198,6255613⟩,
  ⟨6058918,6244253⟩,
  ⟨6048001,6233273⟩,
  ⟨6037424,6222647⟩,
  ⟨6027165,6212354⟩
]

theorem screenA606900Block00000_00032 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00000 screenA606900Boundary00032 screenA606900Rows00000_00032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 0 screenA606900Rows00000_00032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows00032_00064 : List CellEndpoint := [
  ⟨6017207,6202371⟩,
  ⟨6007531,6192682⟩,
  ⟨5998122,6183267⟩,
  ⟨5988964,6174113⟩,
  ⟨5980044,6165204⟩,
  ⟨5971350,6156527⟩,
  ⟨5962870,6148071⟩,
  ⟨5954594,6139823⟩,
  ⟨5946511,6131775⟩,
  ⟨5938614,6123915⟩,
  ⟨5930892,6116235⟩,
  ⟨5923339,6108728⟩,
  ⟨5915947,6101384⟩,
  ⟨5908708,6094197⟩,
  ⟨5901617,6087160⟩,
  ⟨5894668,6080268⟩,
  ⟨5887855,6073513⟩,
  ⟨5881171,6066890⟩,
  ⟨5874613,6060395⟩,
  ⟨5868176,6054022⟩,
  ⟨5861855,6047766⟩,
  ⟨5855646,6041624⟩,
  ⟨5849544,6035590⟩,
  ⟨5843547,6029662⟩,
  ⟨5837650,6023835⟩,
  ⟨5831850,6018106⟩,
  ⟨5826144,6012471⟩,
  ⟨5820529,6006928⟩,
  ⟨5815001,6001474⟩,
  ⟨5809559,5996105⟩,
  ⟨5804199,5990819⟩,
  ⟨5798918,5985613⟩
]

theorem screenA606900Block00032_00064 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00032 screenA606900Boundary00064 screenA606900Rows00032_00064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 32 screenA606900Rows00032_00064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows00064_00096 : List CellEndpoint := [
  ⟨5793715,5980485⟩,
  ⟨5788588,5975432⟩,
  ⟨5783533,5970452⟩,
  ⟨5778549,5965544⟩,
  ⟨5773633,5960704⟩,
  ⟨5768785,5955932⟩,
  ⟨5764001,5951224⟩,
  ⟨5759281,5946580⟩,
  ⟨5754622,5941998⟩,
  ⟨5750024,5937475⟩,
  ⟨5745483,5933011⟩,
  ⟨5740999,5928603⟩,
  ⟨5736571,5924251⟩,
  ⟨5732197,5919953⟩,
  ⟨5727875,5915707⟩,
  ⟨5723604,5911512⟩,
  ⟨5719384,5907368⟩,
  ⟨5715212,5903272⟩,
  ⟨5711089,5899224⟩,
  ⟨5707012,5895223⟩,
  ⟨5702980,5891266⟩,
  ⟨5698993,5887354⟩,
  ⟨5695049,5883486⟩,
  ⟨5691148,5879660⟩,
  ⟨5687289,5875875⟩,
  ⟨5683470,5872130⟩,
  ⟨5679691,5868426⟩,
  ⟨5675951,5864760⟩,
  ⟨5672249,5861132⟩,
  ⟨5668585,5857541⟩,
  ⟨5664957,5853986⟩,
  ⟨5661365,5850467⟩
]

theorem screenA606900Block00064_00096 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00064 screenA606900Boundary00096 screenA606900Rows00064_00096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 64 screenA606900Rows00064_00096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows00096_00128 : List CellEndpoint := [
  ⟨5657808,5846983⟩,
  ⟨5654285,5843533⟩,
  ⟨5650796,5840117⟩,
  ⟨5647340,5836733⟩,
  ⟨5643917,5833382⟩,
  ⟨5640525,5830062⟩,
  ⟨5637165,5826773⟩,
  ⟨5633835,5823514⟩,
  ⟨5630535,5820285⟩,
  ⟨5627265,5817086⟩,
  ⟨5624023,5813915⟩,
  ⟨5620810,5810772⟩,
  ⟨5617625,5807657⟩,
  ⟨5614467,5804569⟩,
  ⟨5611337,5801508⟩,
  ⟨5608232,5798473⟩,
  ⟨5605154,5795463⟩,
  ⟨5602101,5792479⟩,
  ⟨5599074,5789520⟩,
  ⟨5596071,5786585⟩,
  ⟨5593092,5783674⟩,
  ⟨5590137,5780787⟩,
  ⟨5587206,5777923⟩,
  ⟨5584297,5775082⟩,
  ⟨5581412,5772263⟩,
  ⟨5578549,5769467⟩,
  ⟨5575708,5766692⟩,
  ⟨5572888,5763939⟩,
  ⟨5570090,5761206⟩,
  ⟨5567313,5758495⟩,
  ⟨5564556,5755803⟩,
  ⟨5561820,5753132⟩
]

theorem screenA606900Block00096_00128 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00096 screenA606900Boundary00128 screenA606900Rows00096_00128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 96 screenA606900Rows00096_00128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows00128_00160 : List CellEndpoint := [
  ⟨5559104,5750481⟩,
  ⟨5556407,5747849⟩,
  ⟨5553730,5745237⟩,
  ⟨5551072,5742643⟩,
  ⟨5548433,5740068⟩,
  ⟨5545813,5737511⟩,
  ⟨5543211,5734972⟩,
  ⟨5540627,5732452⟩,
  ⟨5538061,5729948⟩,
  ⟨5535512,5727462⟩,
  ⟨5532981,5724993⟩,
  ⟨5530466,5722541⟩,
  ⟨5527969,5720106⟩,
  ⟨5525488,5717687⟩,
  ⟨5523024,5715284⟩,
  ⟨5520575,5712897⟩,
  ⟨5518143,5710526⟩,
  ⟨5515726,5708170⟩,
  ⟨5513325,5705829⟩,
  ⟨5510939,5703504⟩,
  ⟨5508569,5701193⟩,
  ⟨5506213,5698897⟩,
  ⟨5503872,5696616⟩,
  ⟨5501545,5694348⟩,
  ⟨5499233,5692095⟩,
  ⟨5496934,5689856⟩,
  ⟨5494650,5687631⟩,
  ⟨5492380,5685419⟩,
  ⟨5490123,5683221⟩,
  ⟨5487880,5681036⟩,
  ⟨5485650,5678864⟩,
  ⟨5483433,5676705⟩
]

theorem screenA606900Block00128_00160 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00128 screenA606900Boundary00160 screenA606900Rows00128_00160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 128 screenA606900Rows00128_00160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows00160_00192 : List CellEndpoint := [
  ⟨5481229,5674559⟩,
  ⟨5479038,5672425⟩,
  ⟨5476860,5670304⟩,
  ⟨5474694,5668195⟩,
  ⟨5472541,5666098⟩,
  ⟨5470399,5664013⟩,
  ⟨5468270,5661940⟩,
  ⟨5466153,5659879⟩,
  ⟨5464047,5657830⟩,
  ⟨5461954,5655792⟩,
  ⟨5459871,5653765⟩,
  ⟨5457801,5651750⟩,
  ⟨5455741,5649745⟩,
  ⟨5453693,5647752⟩,
  ⟨5451655,5645769⟩,
  ⟨5449629,5643797⟩,
  ⟨5447613,5641836⟩,
  ⟨5445608,5639885⟩,
  ⟨5443613,5637944⟩,
  ⟨5441629,5636014⟩,
  ⟨5439655,5634094⟩,
  ⟨5437692,5632184⟩,
  ⟨5435738,5630284⟩,
  ⟨5433795,5628393⟩,
  ⟨5431861,5626513⟩,
  ⟨5429937,5624642⟩,
  ⟨5428023,5622780⟩,
  ⟨5426118,5620928⟩,
  ⟨5424223,5619085⟩,
  ⟨5422338,5617251⟩,
  ⟨5420461,5615427⟩,
  ⟨5418594,5613611⟩
]

theorem screenA606900Block00160_00192 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00160 screenA606900Boundary00192 screenA606900Rows00160_00192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 160 screenA606900Rows00160_00192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows00192_00224 : List CellEndpoint := [
  ⟨5416736,5611805⟩,
  ⟨5414887,5610007⟩,
  ⟨5413046,5608218⟩,
  ⟨5411215,5606438⟩,
  ⟨5409392,5604666⟩,
  ⟨5407578,5602903⟩,
  ⟨5405773,5601148⟩,
  ⟨5403976,5599401⟩,
  ⟨5402188,5597663⟩,
  ⟨5400407,5595933⟩,
  ⟨5398635,5594211⟩,
  ⟨5396872,5592497⟩,
  ⟨5395116,5590791⟩,
  ⟨5393368,5589092⟩,
  ⟨5391628,5587402⟩,
  ⟨5389896,5585719⟩,
  ⟨5388172,5584044⟩,
  ⟨5386456,5582377⟩,
  ⟨5384747,5580717⟩,
  ⟨5383046,5579064⟩,
  ⟨5381352,5577419⟩,
  ⟨5379666,5575781⟩,
  ⟨5377987,5574150⟩,
  ⟨5376316,5572526⟩,
  ⟨5374651,5570910⟩,
  ⟨5372994,5569300⟩,
  ⟨5371344,5567698⟩,
  ⟨5369701,5566102⟩,
  ⟨5368065,5564513⟩,
  ⟨5366436,5562931⟩,
  ⟨5364813,5561356⟩,
  ⟨5363198,5559787⟩
]

theorem screenA606900Block00192_00224 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00192 screenA606900Boundary00224 screenA606900Rows00192_00224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 192 screenA606900Rows00192_00224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows00224_00256 : List CellEndpoint := [
  ⟨5361589,5558225⟩,
  ⟨5359987,5556670⟩,
  ⟨5358392,5555121⟩,
  ⟨5356803,5553578⟩,
  ⟨5355221,5552042⟩,
  ⟨5353645,5550512⟩,
  ⟨5352075,5548988⟩,
  ⟨5350512,5547471⟩,
  ⟨5348955,5545960⟩,
  ⟨5347405,5544455⟩,
  ⟨5345860,5542956⟩,
  ⟨5344322,5541463⟩,
  ⟨5342790,5539976⟩,
  ⟨5341264,5538495⟩,
  ⟨5339744,5537019⟩,
  ⟨5338229,5535550⟩,
  ⟨5336721,5534086⟩,
  ⟨5335219,5532628⟩,
  ⟨5333722,5531176⟩,
  ⟨5332231,5529729⟩,
  ⟨5330746,5528288⟩,
  ⟨5329266,5526853⟩,
  ⟨5327793,5525423⟩,
  ⟨5326324,5523998⟩,
  ⟨5324861,5522579⟩,
  ⟨5323404,5521165⟩,
  ⟨5321952,5519757⟩,
  ⟨5320506,5518353⟩,
  ⟨5319065,5516955⟩,
  ⟨5317629,5515563⟩,
  ⟨5316198,5514175⟩,
  ⟨5314773,5512793⟩
]

theorem screenA606900Block00224_00256 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00224 screenA606900Boundary00256 screenA606900Rows00224_00256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 224 screenA606900Rows00224_00256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows00256_00288 : List CellEndpoint := [
  ⟨5313353,5511415⟩,
  ⟨5311938,5510043⟩,
  ⟨5310528,5508676⟩,
  ⟨5309124,5507313⟩,
  ⟨5307724,5505956⟩,
  ⟨5306329,5504603⟩,
  ⟨5304940,5503256⟩,
  ⟨5303555,5501913⟩,
  ⟨5302175,5500575⟩,
  ⟨5300800,5499242⟩,
  ⟨5299430,5497913⟩,
  ⟨5298065,5496589⟩,
  ⟨5296704,5495270⟩,
  ⟨5295348,5493955⟩,
  ⟨5293997,5492645⟩,
  ⟨5292650,5491340⟩,
  ⟨5291309,5490039⟩,
  ⟨5289971,5488742⟩,
  ⟨5288638,5487450⟩,
  ⟨5287310,5486163⟩,
  ⟨5285986,5484880⟩,
  ⟨5284667,5483601⟩,
  ⟨5283352,5482326⟩,
  ⟨5282042,5481056⟩,
  ⟨5280736,5479790⟩,
  ⟨5279434,5478528⟩,
  ⟨5278136,5477271⟩,
  ⟨5276843,5476018⟩,
  ⟨5275554,5474768⟩,
  ⟨5274270,5473523⟩,
  ⟨5272989,5472282⟩,
  ⟨5271713,5471045⟩
]

theorem screenA606900Block00256_00288 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00256 screenA606900Boundary00288 screenA606900Rows00256_00288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 256 screenA606900Rows00256_00288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows00288_00320 : List CellEndpoint := [
  ⟨5270441,5469813⟩,
  ⟨5269172,5468584⟩,
  ⟨5267908,5467359⟩,
  ⟨5266648,5466138⟩,
  ⟨5265393,5464921⟩,
  ⟨5264141,5463708⟩,
  ⟨5262893,5462499⟩,
  ⟨5261649,5461294⟩,
  ⟨5260408,5460092⟩,
  ⟨5259172,5458894⟩,
  ⟨5257940,5457701⟩,
  ⟨5256711,5456510⟩,
  ⟨5255487,5455324⟩,
  ⟨5254266,5454141⟩,
  ⟨5253049,5452962⟩,
  ⟨5251835,5451787⟩,
  ⟨5250626,5450615⟩,
  ⟨5249420,5449447⟩,
  ⟨5248218,5448283⟩,
  ⟨5247019,5447122⟩,
  ⟨5245824,5445964⟩,
  ⟨5244633,5444810⟩,
  ⟨5243445,5443660⟩,
  ⟨5242261,5442513⟩,
  ⟨5241080,5441369⟩,
  ⟨5239903,5440229⟩,
  ⟨5238729,5439093⟩,
  ⟨5237559,5437960⟩,
  ⟨5236392,5436830⟩,
  ⟨5235229,5435703⟩,
  ⟨5234069,5434580⟩,
  ⟨5232912,5433460⟩
]

theorem screenA606900Block00288_00320 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00288 screenA606900Boundary00320 screenA606900Rows00288_00320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 288 screenA606900Rows00288_00320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows00320_00352 : List CellEndpoint := [
  ⟨5231759,5432344⟩,
  ⟨5230609,5431230⟩,
  ⟨5229463,5430120⟩,
  ⟨5228320,5429013⟩,
  ⟨5227180,5427910⟩,
  ⟨5226043,5426809⟩,
  ⟨5224910,5425712⟩,
  ⟨5223780,5424618⟩,
  ⟨5222653,5423527⟩,
  ⟨5221529,5422439⟩,
  ⟨5220409,5421354⟩,
  ⟨5219291,5420273⟩,
  ⟨5218177,5419194⟩,
  ⟨5217066,5418118⟩,
  ⟨5215958,5417046⟩,
  ⟨5214853,5415976⟩,
  ⟨5213751,5414910⟩,
  ⟨5212652,5413846⟩,
  ⟨5211557,5412786⟩,
  ⟨5210464,5411728⟩,
  ⟨5209374,5410673⟩,
  ⟨5208287,5409621⟩,
  ⟨5207203,5408572⟩,
  ⟨5206123,5407526⟩,
  ⟨5205045,5406483⟩,
  ⟨5203969,5405442⟩,
  ⟨5202897,5404405⟩,
  ⟨5201828,5403370⟩,
  ⟨5200762,5402338⟩,
  ⟨5199698,5401309⟩,
  ⟨5198637,5400282⟩,
  ⟨5197579,5399259⟩
]

theorem screenA606900Block00320_00352 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00320 screenA606900Boundary00352 screenA606900Rows00320_00352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 320 screenA606900Rows00320_00352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows00352_00384 : List CellEndpoint := [
  ⟨5196524,5398238⟩,
  ⟨5195472,5397219⟩,
  ⟨5194422,5396204⟩,
  ⟨5193376,5395191⟩,
  ⟨5192331,5394181⟩,
  ⟨5191290,5393173⟩,
  ⟨5190251,5392168⟩,
  ⟨5189215,5391166⟩,
  ⟨5188182,5390166⟩,
  ⟨5187152,5389169⟩,
  ⟨5186124,5388175⟩,
  ⟨5185098,5387183⟩,
  ⟨5184076,5386194⟩,
  ⟨5183056,5385207⟩,
  ⟨5182038,5384223⟩,
  ⟨5181023,5383241⟩,
  ⟨5180011,5382262⟩,
  ⟨5179001,5381285⟩,
  ⟨5177994,5380311⟩,
  ⟨5176989,5379339⟩,
  ⟨5175987,5378369⟩,
  ⟨5174987,5377402⟩,
  ⟨5173990,5376438⟩,
  ⟨5172995,5375476⟩,
  ⟨5172003,5374516⟩,
  ⟨5171013,5373559⟩,
  ⟨5170026,5372604⟩,
  ⟨5169041,5371651⟩,
  ⟨5168058,5370701⟩,
  ⟨5167078,5369753⟩,
  ⟨5166101,5368808⟩,
  ⟨5165125,5367865⟩
]

theorem screenA606900Block00352_00384 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00352 screenA606900Boundary00384 screenA606900Rows00352_00384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 352 screenA606900Rows00352_00384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows00384_00416 : List CellEndpoint := [
  ⟨5164152,5366924⟩,
  ⟨5163182,5365985⟩,
  ⟨5162213,5365049⟩,
  ⟨5161247,5364115⟩,
  ⟨5160284,5363183⟩,
  ⟨5159322,5362253⟩,
  ⟨5158363,5361326⟩,
  ⟨5157406,5360401⟩,
  ⟨5156452,5359478⟩,
  ⟨5155500,5358557⟩,
  ⟨5154550,5357639⟩,
  ⟨5153602,5356722⟩,
  ⟨5152656,5355808⟩,
  ⟨5151713,5354896⟩,
  ⟨5150772,5353986⟩,
  ⟨5149833,5353079⟩,
  ⟨5148896,5352173⟩,
  ⟨5147962,5351270⟩,
  ⟨5147029,5350368⟩,
  ⟨5146099,5349469⟩,
  ⟨5145171,5348572⟩,
  ⟨5144245,5347677⟩,
  ⟨5143321,5346784⟩,
  ⟨5142400,5345893⟩,
  ⟨5141480,5345004⟩,
  ⟨5140562,5344117⟩,
  ⟨5139647,5343232⟩,
  ⟨5138734,5342349⟩,
  ⟨5137822,5341468⟩,
  ⟨5136913,5340590⟩,
  ⟨5136006,5339713⟩,
  ⟨5135101,5338838⟩
]

theorem screenA606900Block00384_00416 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00384 screenA606900Boundary00416 screenA606900Rows00384_00416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 384 screenA606900Rows00384_00416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows00416_00448 : List CellEndpoint := [
  ⟨5134198,5337965⟩,
  ⟨5133296,5337094⟩,
  ⟨5132397,5336225⟩,
  ⟨5131500,5335358⟩,
  ⟨5130605,5334493⟩,
  ⟨5129712,5333630⟩,
  ⟨5128821,5332768⟩,
  ⟨5127931,5331909⟩,
  ⟨5127044,5331052⟩,
  ⟨5126159,5330196⟩,
  ⟨5125275,5329342⟩,
  ⟨5124394,5328491⟩,
  ⟨5123514,5327641⟩,
  ⟨5122637,5326793⟩,
  ⟨5121761,5325946⟩,
  ⟨5120887,5325102⟩,
  ⟨5120015,5324259⟩,
  ⟨5119145,5323419⟩,
  ⟨5118277,5322580⟩,
  ⟨5117410,5321743⟩,
  ⟨5116546,5320907⟩,
  ⟨5115683,5320074⟩,
  ⟨5114822,5319242⟩,
  ⟨5113963,5318412⟩,
  ⟨5113106,5317584⟩,
  ⟨5112250,5316758⟩,
  ⟨5111397,5315933⟩,
  ⟨5110545,5315110⟩,
  ⟨5109695,5314289⟩,
  ⟨5108846,5313469⟩,
  ⟨5108000,5312651⟩,
  ⟨5107155,5311835⟩
]

theorem screenA606900Block00416_00448 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00416 screenA606900Boundary00448 screenA606900Rows00416_00448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 416 screenA606900Rows00416_00448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows00448_00480 : List CellEndpoint := [
  ⟨5106312,5311021⟩,
  ⟨5105471,5310208⟩,
  ⟨5104631,5309398⟩,
  ⟨5103794,5308588⟩,
  ⟨5102958,5307781⟩,
  ⟨5102123,5306975⟩,
  ⟨5101291,5306171⟩,
  ⟨5100460,5305368⟩,
  ⟨5099630,5304567⟩,
  ⟨5098803,5303768⟩,
  ⟨5097977,5302970⟩,
  ⟨5097153,5302174⟩,
  ⟨5096330,5301380⟩,
  ⟨5095509,5300587⟩,
  ⟨5094690,5299796⟩,
  ⟨5093873,5299006⟩,
  ⟨5093057,5298218⟩,
  ⟨5092242,5297431⟩,
  ⟨5091430,5296647⟩,
  ⟨5090619,5295863⟩,
  ⟨5089809,5295082⟩,
  ⟨5089001,5294302⟩,
  ⟨5088195,5293523⟩,
  ⟨5087390,5292746⟩,
  ⟨5086587,5291970⟩,
  ⟨5085786,5291196⟩,
  ⟨5084986,5290424⟩,
  ⟨5084187,5289653⟩,
  ⟨5083391,5288884⟩,
  ⟨5082595,5288116⟩,
  ⟨5081802,5287349⟩,
  ⟨5081009,5286585⟩
]

theorem screenA606900Block00448_00480 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00448 screenA606900Boundary00480 screenA606900Rows00448_00480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 448 screenA606900Rows00448_00480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows00480_00512 : List CellEndpoint := [
  ⟨5080219,5285821⟩,
  ⟨5079430,5285059⟩,
  ⟨5078642,5284299⟩,
  ⟨5077856,5283540⟩,
  ⟨5077071,5282782⟩,
  ⟨5076288,5282026⟩,
  ⟨5075507,5281272⟩,
  ⟨5074727,5280519⟩,
  ⟨5073948,5279767⟩,
  ⟨5073171,5279017⟩,
  ⟨5072395,5278268⟩,
  ⟨5071621,5277521⟩,
  ⟨5070849,5276775⟩,
  ⟨5070077,5276030⟩,
  ⟨5069308,5275287⟩,
  ⟨5068539,5274545⟩,
  ⟨5067772,5273805⟩,
  ⟨5067007,5273066⟩,
  ⟨5066243,5272328⟩,
  ⟨5065480,5271592⟩,
  ⟨5064719,5270857⟩,
  ⟨5063959,5270124⟩,
  ⟨5063201,5269392⟩,
  ⟨5062444,5268661⟩,
  ⟨5061688,5267932⟩,
  ⟨5060934,5267204⟩,
  ⟨5060181,5266477⟩,
  ⟨5059430,5265752⟩,
  ⟨5058679,5265028⟩,
  ⟨5057931,5264306⟩,
  ⟨5057183,5263584⟩,
  ⟨5056437,5262864⟩
]

theorem screenA606900Block00480_00512 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00480 screenA606900Boundary00512 screenA606900Rows00480_00512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 480 screenA606900Rows00480_00512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows00000_00064 : List CellEndpoint := screenA606900Rows00000_00032++screenA606900Rows00032_00064
theorem screenA606900Block00000_00064 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00000 screenA606900Boundary00064 screenA606900Rows00000_00064 :=
  screenA606900Block00000_00032.append screenA606900Block00032_00064

def screenA606900Rows00064_00128 : List CellEndpoint := screenA606900Rows00064_00096++screenA606900Rows00096_00128
theorem screenA606900Block00064_00128 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00064 screenA606900Boundary00128 screenA606900Rows00064_00128 :=
  screenA606900Block00064_00096.append screenA606900Block00096_00128

def screenA606900Rows00000_00128 : List CellEndpoint := screenA606900Rows00000_00064++screenA606900Rows00064_00128
theorem screenA606900Block00000_00128 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00000 screenA606900Boundary00128 screenA606900Rows00000_00128 :=
  screenA606900Block00000_00064.append screenA606900Block00064_00128

def screenA606900Rows00128_00192 : List CellEndpoint := screenA606900Rows00128_00160++screenA606900Rows00160_00192
theorem screenA606900Block00128_00192 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00128 screenA606900Boundary00192 screenA606900Rows00128_00192 :=
  screenA606900Block00128_00160.append screenA606900Block00160_00192

def screenA606900Rows00192_00256 : List CellEndpoint := screenA606900Rows00192_00224++screenA606900Rows00224_00256
theorem screenA606900Block00192_00256 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00192 screenA606900Boundary00256 screenA606900Rows00192_00256 :=
  screenA606900Block00192_00224.append screenA606900Block00224_00256

def screenA606900Rows00128_00256 : List CellEndpoint := screenA606900Rows00128_00192++screenA606900Rows00192_00256
theorem screenA606900Block00128_00256 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00128 screenA606900Boundary00256 screenA606900Rows00128_00256 :=
  screenA606900Block00128_00192.append screenA606900Block00192_00256

def screenA606900Rows00000_00256 : List CellEndpoint := screenA606900Rows00000_00128++screenA606900Rows00128_00256
theorem screenA606900Block00000_00256 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00000 screenA606900Boundary00256 screenA606900Rows00000_00256 :=
  screenA606900Block00000_00128.append screenA606900Block00128_00256

def screenA606900Rows00256_00320 : List CellEndpoint := screenA606900Rows00256_00288++screenA606900Rows00288_00320
theorem screenA606900Block00256_00320 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00256 screenA606900Boundary00320 screenA606900Rows00256_00320 :=
  screenA606900Block00256_00288.append screenA606900Block00288_00320

def screenA606900Rows00320_00384 : List CellEndpoint := screenA606900Rows00320_00352++screenA606900Rows00352_00384
theorem screenA606900Block00320_00384 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00320 screenA606900Boundary00384 screenA606900Rows00320_00384 :=
  screenA606900Block00320_00352.append screenA606900Block00352_00384

def screenA606900Rows00256_00384 : List CellEndpoint := screenA606900Rows00256_00320++screenA606900Rows00320_00384
theorem screenA606900Block00256_00384 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00256 screenA606900Boundary00384 screenA606900Rows00256_00384 :=
  screenA606900Block00256_00320.append screenA606900Block00320_00384

def screenA606900Rows00384_00448 : List CellEndpoint := screenA606900Rows00384_00416++screenA606900Rows00416_00448
theorem screenA606900Block00384_00448 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00384 screenA606900Boundary00448 screenA606900Rows00384_00448 :=
  screenA606900Block00384_00416.append screenA606900Block00416_00448

def screenA606900Rows00448_00512 : List CellEndpoint := screenA606900Rows00448_00480++screenA606900Rows00480_00512
theorem screenA606900Block00448_00512 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00448 screenA606900Boundary00512 screenA606900Rows00448_00512 :=
  screenA606900Block00448_00480.append screenA606900Block00480_00512

def screenA606900Rows00384_00512 : List CellEndpoint := screenA606900Rows00384_00448++screenA606900Rows00448_00512
theorem screenA606900Block00384_00512 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00384 screenA606900Boundary00512 screenA606900Rows00384_00512 :=
  screenA606900Block00384_00448.append screenA606900Block00448_00512

def screenA606900Rows00256_00512 : List CellEndpoint := screenA606900Rows00256_00384++screenA606900Rows00384_00512
theorem screenA606900Block00256_00512 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00256 screenA606900Boundary00512 screenA606900Rows00256_00512 :=
  screenA606900Block00256_00384.append screenA606900Block00384_00512

def screenA606900Rows00000_00512 : List CellEndpoint := screenA606900Rows00000_00256++screenA606900Rows00256_00512
theorem screenA606900Block00000_00512 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00000 screenA606900Boundary00512 screenA606900Rows00000_00512 :=
  screenA606900Block00000_00256.append screenA606900Block00256_00512

end V8.RealModel.ScreenGrid
