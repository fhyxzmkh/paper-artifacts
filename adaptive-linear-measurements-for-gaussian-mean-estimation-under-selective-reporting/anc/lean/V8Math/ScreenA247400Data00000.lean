import V8Math.ScreenA247400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA247400Rows00000_00032 : List CellEndpoint := [
  ⟨6930412,8000000⟩,
  ⟨6731566,7084182⟩,
  ⟨6612590,6889606⟩,
  ⟨6526914,6773296⟩,
  ⟨6459710,6689595⟩,
  ⟨6404299,6623973⟩,
  ⟨6357090,6569890⟩,
  ⟨6315923,6523828⟩,
  ⟨6279397,6483674⟩,
  ⟨6246551,6448057⟩,
  ⟨6216695,6416036⟩,
  ⟨6189319,6386938⟩,
  ⟨6164033,6360262⟩,
  ⟨6140534,6335627⟩,
  ⟨6118579,6312738⟩,
  ⟨6097973,6291356⟩,
  ⟨6078557,6271293⟩,
  ⟨6060196,6252390⟩,
  ⟨6042780,6234517⟩,
  ⟨6026213,6217566⟩,
  ⟨6010414,6201444⟩,
  ⟨5995313,6186072⟩,
  ⟨5980850,6171380⟩,
  ⟨5966971,6157311⟩,
  ⟨5953630,6143812⟩,
  ⟨5940785,6130837⟩,
  ⟨5928400,6118347⟩,
  ⟨5916443,6106305⟩,
  ⟨5904883,6094680⟩,
  ⟨5893695,6083442⟩,
  ⟨5882854,6072567⟩,
  ⟨5872340,6062031⟩
]

theorem screenA247400Block00000_00032 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00000 screenA247400Boundary00032 screenA247400Rows00000_00032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 0 screenA247400Rows00000_00032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows00032_00064 : List CellEndpoint := [
  ⟨5862132,6051812⟩,
  ⟨5852213,6041893⟩,
  ⟨5842566,6032254⟩,
  ⟨5833176,6022882⟩,
  ⟨5824030,6013759⟩,
  ⟨5815114,6004875⟩,
  ⟨5806418,5996215⟩,
  ⟨5797930,5987768⟩,
  ⟨5789640,5979525⟩,
  ⟨5781539,5971474⟩,
  ⟨5773619,5963608⟩,
  ⟨5765870,5955918⟩,
  ⟨5758286,5948395⟩,
  ⟨5750860,5941032⟩,
  ⟨5743585,5933823⟩,
  ⟨5736454,5926760⟩,
  ⟨5729462,5919839⟩,
  ⟨5722604,5913053⟩,
  ⟨5715873,5906397⟩,
  ⟨5709267,5899866⟩,
  ⟨5702779,5893454⟩,
  ⟨5696405,5887159⟩,
  ⟨5690142,5880975⟩,
  ⟨5683986,5874899⟩,
  ⟨5677932,5868926⟩,
  ⟨5671977,5863053⟩,
  ⟨5666119,5857277⟩,
  ⟨5660353,5851595⟩,
  ⟨5654678,5846003⟩,
  ⟨5649089,5840498⟩,
  ⟨5643585,5835078⟩,
  ⟨5638162,5829740⟩
]

theorem screenA247400Block00032_00064 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00032 screenA247400Boundary00064 screenA247400Rows00032_00064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 32 screenA247400Rows00032_00064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows00064_00096 : List CellEndpoint := [
  ⟨5632819,5824482⟩,
  ⟨5627553,5819300⟩,
  ⟨5622361,5814194⟩,
  ⟨5617242,5809160⟩,
  ⟨5612193,5804197⟩,
  ⟨5607212,5799302⟩,
  ⟨5602298,5794474⟩,
  ⟨5597449,5789711⟩,
  ⟨5592663,5785010⟩,
  ⟨5587938,5780371⟩,
  ⟨5583273,5775792⟩,
  ⟨5578666,5771271⟩,
  ⟨5574116,5766806⟩,
  ⟨5569621,5762396⟩,
  ⟨5565180,5758040⟩,
  ⟨5560792,5753737⟩,
  ⟨5556454,5749485⟩,
  ⟨5552167,5745282⟩,
  ⟨5547929,5741129⟩,
  ⟨5543739,5737023⟩,
  ⟨5539595,5732963⟩,
  ⟨5535497,5728949⟩,
  ⟨5531443,5724979⟩,
  ⟨5527433,5721052⟩,
  ⟨5523466,5717168⟩,
  ⟨5519540,5713325⟩,
  ⟨5515655,5709523⟩,
  ⟨5511810,5705760⟩,
  ⟨5508004,5702036⟩,
  ⟨5504236,5698350⟩,
  ⟨5500506,5694702⟩,
  ⟨5496813,5691089⟩
]

theorem screenA247400Block00064_00096 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00064 screenA247400Boundary00096 screenA247400Rows00064_00096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 64 screenA247400Rows00064_00096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows00096_00128 : List CellEndpoint := [
  ⟨5493155,5687513⟩,
  ⟨5489533,5683971⟩,
  ⟨5485945,5680464⟩,
  ⟨5482391,5676990⟩,
  ⟨5478871,5673550⟩,
  ⟨5475383,5670141⟩,
  ⟨5471926,5666764⟩,
  ⟨5468502,5663419⟩,
  ⟨5465108,5660103⟩,
  ⟨5461744,5656818⟩,
  ⟨5458410,5653562⟩,
  ⟨5455105,5650335⟩,
  ⟨5451829,5647136⟩,
  ⟨5448580,5643965⟩,
  ⟨5445360,5640821⟩,
  ⟨5442166,5637704⟩,
  ⟨5438999,5634614⟩,
  ⟨5435859,5631549⟩,
  ⟨5432744,5628510⟩,
  ⟨5429654,5625496⟩,
  ⟨5426589,5622506⟩,
  ⟨5423549,5619540⟩,
  ⟨5420533,5616599⟩,
  ⟨5417540,5613680⟩,
  ⟨5414571,5610785⟩,
  ⟨5411625,5607913⟩,
  ⟨5408701,5605062⟩,
  ⟨5405799,5602234⟩,
  ⟨5402920,5599427⟩,
  ⟨5400061,5596641⟩,
  ⟨5397224,5593876⟩,
  ⟨5394408,5591132⟩
]

theorem screenA247400Block00096_00128 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00096 screenA247400Boundary00128 screenA247400Rows00096_00128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 96 screenA247400Rows00096_00128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows00128_00160 : List CellEndpoint := [
  ⟨5391613,5588408⟩,
  ⟨5388837,5585704⟩,
  ⟨5386082,5583020⟩,
  ⟨5383346,5580355⟩,
  ⟨5380630,5577709⟩,
  ⟨5377932,5575082⟩,
  ⟨5375254,5572473⟩,
  ⟨5372594,5569883⟩,
  ⟨5369952,5567311⟩,
  ⟨5367328,5564756⟩,
  ⟨5364722,5562219⟩,
  ⟨5362134,5559699⟩,
  ⟨5359563,5557196⟩,
  ⟨5357008,5554710⟩,
  ⟨5354471,5552241⟩,
  ⟨5351950,5549787⟩,
  ⟨5349446,5547350⟩,
  ⟨5346957,5544929⟩,
  ⟨5344485,5542523⟩,
  ⟨5342028,5540133⟩,
  ⟨5339587,5537758⟩,
  ⟨5337161,5535398⟩,
  ⟨5334750,5533053⟩,
  ⟨5332354,5530723⟩,
  ⟨5329972,5528407⟩,
  ⟨5327606,5526105⟩,
  ⟨5325253,5523817⟩,
  ⟨5322915,5521544⟩,
  ⟨5320591,5519284⟩,
  ⟨5318280,5517037⟩,
  ⟨5315983,5514805⟩,
  ⟨5313700,5512585⟩
]

theorem screenA247400Block00128_00160 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00128 screenA247400Boundary00160 screenA247400Rows00128_00160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 128 screenA247400Rows00128_00160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows00160_00192 : List CellEndpoint := [
  ⟨5311430,5510378⟩,
  ⟨5309173,5508185⟩,
  ⟨5306929,5506004⟩,
  ⟨5304698,5503835⟩,
  ⟨5302480,5501679⟩,
  ⟨5300274,5499536⟩,
  ⟨5298080,5497405⟩,
  ⟨5295899,5495285⟩,
  ⟨5293730,5493178⟩,
  ⟨5291573,5491082⟩,
  ⟨5289428,5488998⟩,
  ⟨5287294,5486925⟩,
  ⟨5285172,5484864⟩,
  ⟨5283062,5482814⟩,
  ⟨5280962,5480775⟩,
  ⟨5278874,5478747⟩,
  ⟨5276797,5476730⟩,
  ⟨5274731,5474724⟩,
  ⟨5272676,5472728⟩,
  ⟨5270631,5470743⟩,
  ⟨5268597,5468768⟩,
  ⟨5266574,5466804⟩,
  ⟨5264561,5464849⟩,
  ⟨5262558,5462905⟩,
  ⟨5260565,5460970⟩,
  ⟨5258583,5459046⟩,
  ⟨5256610,5457131⟩,
  ⟨5254647,5455226⟩,
  ⟨5252694,5453330⟩,
  ⟨5250750,5451444⟩,
  ⟨5248816,5449567⟩,
  ⟨5246892,5447700⟩
]

theorem screenA247400Block00160_00192 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00160 screenA247400Boundary00192 screenA247400Rows00160_00192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 160 screenA247400Rows00160_00192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows00192_00224 : List CellEndpoint := [
  ⟨5244976,5445841⟩,
  ⟨5243070,5443992⟩,
  ⟨5241174,5442151⟩,
  ⟨5239286,5440320⟩,
  ⟨5237407,5438497⟩,
  ⟨5235537,5436683⟩,
  ⟨5233676,5434878⟩,
  ⟨5231824,5433081⟩,
  ⟨5229980,5431292⟩,
  ⟨5228145,5429512⟩,
  ⟨5226318,5427740⟩,
  ⟨5224499,5425977⟩,
  ⟨5222689,5424221⟩,
  ⟨5220887,5422474⟩,
  ⟨5219094,5420735⟩,
  ⟨5217308,5419003⟩,
  ⟨5215530,5417279⟩,
  ⟨5213761,5415564⟩,
  ⟨5211999,5413855⟩,
  ⟨5210245,5412155⟩,
  ⟨5208498,5410462⟩,
  ⟨5206760,5408776⟩,
  ⟨5205028,5407098⟩,
  ⟨5203305,5405427⟩,
  ⟨5201588,5403763⟩,
  ⟨5199880,5402107⟩,
  ⟨5198178,5400458⟩,
  ⟨5196484,5398815⟩,
  ⟨5194796,5397180⟩,
  ⟨5193116,5395552⟩,
  ⟨5191443,5393931⟩,
  ⟨5189777,5392316⟩
]

theorem screenA247400Block00192_00224 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00192 screenA247400Boundary00224 screenA247400Rows00192_00224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 192 screenA247400Rows00192_00224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows00224_00256 : List CellEndpoint := [
  ⟨5188118,5390708⟩,
  ⟨5186466,5389107⟩,
  ⟨5184820,5387513⟩,
  ⟨5183182,5385925⟩,
  ⟨5181549,5384344⟩,
  ⟨5179924,5382769⟩,
  ⟨5178305,5381201⟩,
  ⟨5176693,5379639⟩,
  ⟨5175087,5378084⟩,
  ⟨5173488,5376534⟩,
  ⟨5171895,5374991⟩,
  ⟨5170308,5373454⟩,
  ⟨5168727,5371923⟩,
  ⟨5167153,5370399⟩,
  ⟨5165585,5368880⟩,
  ⟨5164023,5367367⟩,
  ⟨5162467,5365860⟩,
  ⟨5160917,5364359⟩,
  ⟨5159373,5362864⟩,
  ⟨5157835,5361375⟩,
  ⟨5156303,5359891⟩,
  ⟨5154776,5358413⟩,
  ⟨5153256,5356941⟩,
  ⟨5151741,5355474⟩,
  ⟨5150231,5354013⟩,
  ⟨5148728,5352557⟩,
  ⟨5147230,5351107⟩,
  ⟨5145737,5349662⟩,
  ⟨5144250,5348223⟩,
  ⟨5142769,5346789⟩,
  ⟨5141293,5345360⟩,
  ⟨5139822,5343936⟩
]

theorem screenA247400Block00224_00256 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00224 screenA247400Boundary00256 screenA247400Rows00224_00256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 224 screenA247400Rows00224_00256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows00256_00288 : List CellEndpoint := [
  ⟨5138357,5342518⟩,
  ⟨5136897,5341105⟩,
  ⟨5135442,5339697⟩,
  ⟨5133992,5338294⟩,
  ⟨5132548,5336896⟩,
  ⟨5131109,5335503⟩,
  ⟨5129675,5334116⟩,
  ⟨5128246,5332733⟩,
  ⟨5126822,5331355⟩,
  ⟨5125403,5329982⟩,
  ⟨5123989,5328613⟩,
  ⟨5122579,5327250⟩,
  ⟨5121175,5325891⟩,
  ⟨5119776,5324537⟩,
  ⟨5118381,5323188⟩,
  ⟨5116991,5321844⟩,
  ⟨5115606,5320504⟩,
  ⟨5114226,5319168⟩,
  ⟨5112850,5317838⟩,
  ⟨5111479,5316511⟩,
  ⟨5110113,5315190⟩,
  ⟨5108751,5313872⟩,
  ⟨5107394,5312560⟩,
  ⟨5106041,5311251⟩,
  ⟨5104693,5309947⟩,
  ⟨5103349,5308648⟩,
  ⟨5102010,5307352⟩,
  ⟨5100675,5306061⟩,
  ⟨5099344,5304774⟩,
  ⟨5098018,5303492⟩,
  ⟨5096696,5302214⟩,
  ⟨5095378,5300939⟩
]

theorem screenA247400Block00256_00288 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00256 screenA247400Boundary00288 screenA247400Rows00256_00288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 256 screenA247400Rows00256_00288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows00288_00320 : List CellEndpoint := [
  ⟨5094065,5299669⟩,
  ⟨5092756,5298403⟩,
  ⟨5091451,5297142⟩,
  ⟨5090150,5295884⟩,
  ⟨5088853,5294630⟩,
  ⟨5087561,5293380⟩,
  ⟨5086272,5292135⟩,
  ⟨5084988,5290893⟩,
  ⟨5083707,5289655⟩,
  ⟨5082431,5288421⟩,
  ⟨5081159,5287191⟩,
  ⟨5079890,5285965⟩,
  ⟨5078626,5284742⟩,
  ⟨5077365,5283524⟩,
  ⟨5076108,5282309⟩,
  ⟨5074855,5281098⟩,
  ⟨5073606,5279891⟩,
  ⟨5072361,5278687⟩,
  ⟨5071119,5277487⟩,
  ⟨5069882,5276291⟩,
  ⟨5068648,5275098⟩,
  ⟨5067417,5273909⟩,
  ⟨5066191,5272724⟩,
  ⟨5064968,5271542⟩,
  ⟨5063748,5270364⟩,
  ⟨5062533,5269189⟩,
  ⟨5061320,5268018⟩,
  ⟨5060112,5266850⟩,
  ⟨5058907,5265686⟩,
  ⟨5057705,5264525⟩,
  ⟨5056507,5263367⟩,
  ⟨5055313,5262213⟩
]

theorem screenA247400Block00288_00320 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00288 screenA247400Boundary00320 screenA247400Rows00288_00320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 288 screenA247400Rows00288_00320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows00320_00352 : List CellEndpoint := [
  ⟨5054122,5261062⟩,
  ⟨5052934,5259915⟩,
  ⟨5051750,5258771⟩,
  ⟨5050570,5257630⟩,
  ⟨5049392,5256493⟩,
  ⟨5048218,5255359⟩,
  ⟨5047048,5254228⟩,
  ⟨5045880,5253100⟩,
  ⟨5044716,5251976⟩,
  ⟨5043555,5250855⟩,
  ⟨5042398,5249737⟩,
  ⟨5041244,5248622⟩,
  ⟨5040093,5247510⟩,
  ⟨5038945,5246401⟩,
  ⟨5037800,5245296⟩,
  ⟨5036659,5244193⟩,
  ⟨5035520,5243094⟩,
  ⟨5034385,5241998⟩,
  ⟨5033253,5240904⟩,
  ⟨5032124,5239814⟩,
  ⟨5030998,5238727⟩,
  ⟨5029876,5237643⟩,
  ⟨5028756,5236561⟩,
  ⟨5027639,5235483⟩,
  ⟨5026525,5234408⟩,
  ⟨5025415,5233335⟩,
  ⟨5024307,5232265⟩,
  ⟨5023202,5231199⟩,
  ⟨5022100,5230135⟩,
  ⟨5021001,5229074⟩,
  ⟨5019905,5228016⟩,
  ⟨5018812,5226960⟩
]

theorem screenA247400Block00320_00352 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00320 screenA247400Boundary00352 screenA247400Rows00320_00352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 320 screenA247400Rows00320_00352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows00352_00384 : List CellEndpoint := [
  ⟨5017722,5225908⟩,
  ⟨5016635,5224858⟩,
  ⟨5015550,5223811⟩,
  ⟨5014468,5222767⟩,
  ⟨5013390,5221725⟩,
  ⟨5012314,5220686⟩,
  ⟨5011240,5219650⟩,
  ⟨5010170,5218617⟩,
  ⟨5009102,5217586⟩,
  ⟨5008037,5216558⟩,
  ⟨5006975,5215533⟩,
  ⟨5005915,5214510⟩,
  ⟨5004858,5213490⟩,
  ⟨5003804,5212473⟩,
  ⟨5002753,5211458⟩,
  ⟨5001704,5210446⟩,
  ⟨5000657,5209436⟩,
  ⟨4999614,5208429⟩,
  ⟨4998573,5207424⟩,
  ⟨4997535,5206422⟩,
  ⟨4996499,5205422⟩,
  ⟨4995466,5204425⟩,
  ⟨4994435,5203431⟩,
  ⟨4993407,5202439⟩,
  ⟨4992381,5201449⟩,
  ⟨4991358,5200462⟩,
  ⟨4990338,5199477⟩,
  ⟨4989320,5198495⟩,
  ⟨4988304,5197515⟩,
  ⟨4987291,5196538⟩,
  ⟨4986280,5195562⟩,
  ⟨4985272,5194590⟩
]

theorem screenA247400Block00352_00384 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00352 screenA247400Boundary00384 screenA247400Rows00352_00384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 352 screenA247400Rows00352_00384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows00384_00416 : List CellEndpoint := [
  ⟨4984266,5193619⟩,
  ⟨4983263,5192651⟩,
  ⟨4982262,5191686⟩,
  ⟨4981263,5190722⟩,
  ⟨4980267,5189761⟩,
  ⟨4979274,5188803⟩,
  ⟨4978282,5187846⟩,
  ⟨4977293,5186892⟩,
  ⟨4976306,5185940⟩,
  ⟨4975322,5184991⟩,
  ⟨4974340,5184043⟩,
  ⟨4973360,5183098⟩,
  ⟨4972383,5182155⟩,
  ⟨4971407,5181215⟩,
  ⟨4970434,5180276⟩,
  ⟨4969464,5179340⟩,
  ⟨4968495,5178406⟩,
  ⟨4967529,5177474⟩,
  ⟨4966565,5176544⟩,
  ⟨4965603,5175617⟩,
  ⟨4964644,5174691⟩,
  ⟨4963686,5173768⟩,
  ⟨4962731,5172847⟩,
  ⟨4961778,5171928⟩,
  ⟨4960827,5171011⟩,
  ⟨4959879,5170096⟩,
  ⟨4958932,5169183⟩,
  ⟨4957988,5168273⟩,
  ⟨4957045,5167364⟩,
  ⟨4956105,5166457⟩,
  ⟨4955167,5165553⟩,
  ⟨4954231,5164650⟩
]

theorem screenA247400Block00384_00416 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00384 screenA247400Boundary00416 screenA247400Rows00384_00416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 384 screenA247400Rows00384_00416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows00416_00448 : List CellEndpoint := [
  ⟨4953297,5163750⟩,
  ⟨4952365,5162851⟩,
  ⟨4951436,5161955⟩,
  ⟨4950508,5161061⟩,
  ⟨4949582,5160168⟩,
  ⟨4948659,5159278⟩,
  ⟨4947737,5158389⟩,
  ⟨4946818,5157503⟩,
  ⟨4945900,5156618⟩,
  ⟨4944984,5155735⟩,
  ⟨4944071,5154854⟩,
  ⟨4943159,5153976⟩,
  ⟨4942250,5153099⟩,
  ⟨4941342,5152224⟩,
  ⟨4940436,5151351⟩,
  ⟨4939532,5150480⟩,
  ⟨4938631,5149610⟩,
  ⟨4937731,5148743⟩,
  ⟨4936833,5147877⟩,
  ⟨4935937,5147013⟩,
  ⟨4935042,5146152⟩,
  ⟨4934150,5145292⟩,
  ⟨4933260,5144433⟩,
  ⟨4932371,5143577⟩,
  ⟨4931484,5142722⟩,
  ⟨4930600,5141870⟩,
  ⟨4929717,5141019⟩,
  ⟨4928836,5140169⟩,
  ⟨4927956,5139322⟩,
  ⟨4927079,5138477⟩,
  ⟨4926203,5137633⟩,
  ⟨4925329,5136791⟩
]

theorem screenA247400Block00416_00448 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00416 screenA247400Boundary00448 screenA247400Rows00416_00448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 416 screenA247400Rows00416_00448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows00448_00480 : List CellEndpoint := [
  ⟨4924457,5135950⟩,
  ⟨4923587,5135112⟩,
  ⟨4922719,5134275⟩,
  ⟨4921852,5133440⟩,
  ⟨4920987,5132606⟩,
  ⟨4920124,5131775⟩,
  ⟨4919263,5130945⟩,
  ⟨4918403,5130116⟩,
  ⟨4917546,5129290⟩,
  ⟨4916689,5128465⟩,
  ⟨4915835,5127642⟩,
  ⟨4914982,5126820⟩,
  ⟨4914131,5126000⟩,
  ⟨4913282,5125182⟩,
  ⟨4912435,5124366⟩,
  ⟨4911589,5123551⟩,
  ⟨4910745,5122737⟩,
  ⟨4909902,5121926⟩,
  ⟨4909061,5121116⟩,
  ⟨4908222,5120307⟩,
  ⟨4907385,5119501⟩,
  ⟨4906549,5118695⟩,
  ⟨4905715,5117892⟩,
  ⟨4904882,5117090⟩,
  ⟨4904051,5116289⟩,
  ⟨4903222,5115491⟩,
  ⟨4902394,5114693⟩,
  ⟨4901568,5113898⟩,
  ⟨4900744,5113103⟩,
  ⟨4899921,5112311⟩,
  ⟨4899100,5111520⟩,
  ⟨4898280,5110730⟩
]

theorem screenA247400Block00448_00480 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00448 screenA247400Boundary00480 screenA247400Rows00448_00480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 448 screenA247400Rows00448_00480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows00480_00512 : List CellEndpoint := [
  ⟨4897462,5109942⟩,
  ⟨4896645,5109156⟩,
  ⟨4895830,5108371⟩,
  ⟨4895017,5107587⟩,
  ⟨4894205,5106806⟩,
  ⟨4893395,5106025⟩,
  ⟨4892586,5105246⟩,
  ⟨4891779,5104469⟩,
  ⟨4890973,5103693⟩,
  ⟨4890169,5102918⟩,
  ⟨4889366,5102145⟩,
  ⟨4888565,5101374⟩,
  ⟨4887766,5100604⟩,
  ⟨4886967,5099835⟩,
  ⟨4886171,5099068⟩,
  ⟨4885376,5098302⟩,
  ⟨4884582,5097538⟩,
  ⟨4883790,5096775⟩,
  ⟨4882999,5096014⟩,
  ⟨4882210,5095254⟩,
  ⟨4881422,5094495⟩,
  ⟨4880635,5093738⟩,
  ⟨4879851,5092982⟩,
  ⟨4879067,5092228⟩,
  ⟨4878285,5091475⟩,
  ⟨4877504,5090723⟩,
  ⟨4876725,5089973⟩,
  ⟨4875948,5089224⟩,
  ⟨4875171,5088477⟩,
  ⟨4874396,5087731⟩,
  ⟨4873623,5086986⟩,
  ⟨4872851,5086243⟩
]

theorem screenA247400Block00480_00512 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00480 screenA247400Boundary00512 screenA247400Rows00480_00512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 480 screenA247400Rows00480_00512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows00000_00064 : List CellEndpoint := screenA247400Rows00000_00032++screenA247400Rows00032_00064
theorem screenA247400Block00000_00064 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00000 screenA247400Boundary00064 screenA247400Rows00000_00064 :=
  screenA247400Block00000_00032.append screenA247400Block00032_00064

def screenA247400Rows00064_00128 : List CellEndpoint := screenA247400Rows00064_00096++screenA247400Rows00096_00128
theorem screenA247400Block00064_00128 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00064 screenA247400Boundary00128 screenA247400Rows00064_00128 :=
  screenA247400Block00064_00096.append screenA247400Block00096_00128

def screenA247400Rows00000_00128 : List CellEndpoint := screenA247400Rows00000_00064++screenA247400Rows00064_00128
theorem screenA247400Block00000_00128 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00000 screenA247400Boundary00128 screenA247400Rows00000_00128 :=
  screenA247400Block00000_00064.append screenA247400Block00064_00128

def screenA247400Rows00128_00192 : List CellEndpoint := screenA247400Rows00128_00160++screenA247400Rows00160_00192
theorem screenA247400Block00128_00192 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00128 screenA247400Boundary00192 screenA247400Rows00128_00192 :=
  screenA247400Block00128_00160.append screenA247400Block00160_00192

def screenA247400Rows00192_00256 : List CellEndpoint := screenA247400Rows00192_00224++screenA247400Rows00224_00256
theorem screenA247400Block00192_00256 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00192 screenA247400Boundary00256 screenA247400Rows00192_00256 :=
  screenA247400Block00192_00224.append screenA247400Block00224_00256

def screenA247400Rows00128_00256 : List CellEndpoint := screenA247400Rows00128_00192++screenA247400Rows00192_00256
theorem screenA247400Block00128_00256 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00128 screenA247400Boundary00256 screenA247400Rows00128_00256 :=
  screenA247400Block00128_00192.append screenA247400Block00192_00256

def screenA247400Rows00000_00256 : List CellEndpoint := screenA247400Rows00000_00128++screenA247400Rows00128_00256
theorem screenA247400Block00000_00256 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00000 screenA247400Boundary00256 screenA247400Rows00000_00256 :=
  screenA247400Block00000_00128.append screenA247400Block00128_00256

def screenA247400Rows00256_00320 : List CellEndpoint := screenA247400Rows00256_00288++screenA247400Rows00288_00320
theorem screenA247400Block00256_00320 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00256 screenA247400Boundary00320 screenA247400Rows00256_00320 :=
  screenA247400Block00256_00288.append screenA247400Block00288_00320

def screenA247400Rows00320_00384 : List CellEndpoint := screenA247400Rows00320_00352++screenA247400Rows00352_00384
theorem screenA247400Block00320_00384 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00320 screenA247400Boundary00384 screenA247400Rows00320_00384 :=
  screenA247400Block00320_00352.append screenA247400Block00352_00384

def screenA247400Rows00256_00384 : List CellEndpoint := screenA247400Rows00256_00320++screenA247400Rows00320_00384
theorem screenA247400Block00256_00384 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00256 screenA247400Boundary00384 screenA247400Rows00256_00384 :=
  screenA247400Block00256_00320.append screenA247400Block00320_00384

def screenA247400Rows00384_00448 : List CellEndpoint := screenA247400Rows00384_00416++screenA247400Rows00416_00448
theorem screenA247400Block00384_00448 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00384 screenA247400Boundary00448 screenA247400Rows00384_00448 :=
  screenA247400Block00384_00416.append screenA247400Block00416_00448

def screenA247400Rows00448_00512 : List CellEndpoint := screenA247400Rows00448_00480++screenA247400Rows00480_00512
theorem screenA247400Block00448_00512 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00448 screenA247400Boundary00512 screenA247400Rows00448_00512 :=
  screenA247400Block00448_00480.append screenA247400Block00480_00512

def screenA247400Rows00384_00512 : List CellEndpoint := screenA247400Rows00384_00448++screenA247400Rows00448_00512
theorem screenA247400Block00384_00512 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00384 screenA247400Boundary00512 screenA247400Rows00384_00512 :=
  screenA247400Block00384_00448.append screenA247400Block00448_00512

def screenA247400Rows00256_00512 : List CellEndpoint := screenA247400Rows00256_00384++screenA247400Rows00384_00512
theorem screenA247400Block00256_00512 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00256 screenA247400Boundary00512 screenA247400Rows00256_00512 :=
  screenA247400Block00256_00384.append screenA247400Block00384_00512

def screenA247400Rows00000_00512 : List CellEndpoint := screenA247400Rows00000_00256++screenA247400Rows00256_00512
theorem screenA247400Block00000_00512 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00000 screenA247400Boundary00512 screenA247400Rows00000_00512 :=
  screenA247400Block00000_00256.append screenA247400Block00256_00512

end V8.RealModel.ScreenGrid
