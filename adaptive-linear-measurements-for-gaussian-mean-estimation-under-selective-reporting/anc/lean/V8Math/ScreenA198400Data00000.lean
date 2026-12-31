import V8Math.ScreenA198400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA198400Rows00000_00032 : List CellEndpoint := [
  ⟨6897483,8000000⟩,
  ⟨6697698,7051944⟩,
  ⟨6578134,6856488⟩,
  ⟨6492023,6739629⟩,
  ⟨6424470,6655522⟩,
  ⟨6368766,6589575⟩,
  ⟨6321303,6535219⟩,
  ⟨6279912,6488921⟩,
  ⟨6243185,6448559⟩,
  ⟨6210156,6412756⟩,
  ⟨6180133,6380565⟩,
  ⟨6152602,6351312⟩,
  ⟨6127172,6324492⟩,
  ⟨6103537,6299724⟩,
  ⟨6081455,6276710⟩,
  ⟨6060729,6255211⟩,
  ⟨6041199,6235036⟩,
  ⟨6022730,6216028⟩,
  ⟨6005210,6198055⟩,
  ⟨5988544,6181009⟩,
  ⟨5972650,6164796⟩,
  ⟨5957459,6149336⟩,
  ⟨5942908,6134561⟩,
  ⟨5928945,6120411⟩,
  ⟨5915522,6106834⟩,
  ⟨5902599,6093785⟩,
  ⟨5890138,6081222⟩,
  ⟨5878106,6069110⟩,
  ⟨5866475,6057416⟩,
  ⟨5855217,6046113⟩,
  ⟨5844309,6035174⟩,
  ⟨5833729,6024575⟩
]

theorem screenA198400Block00000_00032 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00000 screenA198400Boundary00032 screenA198400Rows00000_00032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 0 screenA198400Rows00000_00032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows00032_00064 : List CellEndpoint := [
  ⟨5823457,6014296⟩,
  ⟨5813475,6004318⟩,
  ⟨5803767,5994622⟩,
  ⟨5794317,5985193⟩,
  ⟨5785113,5976016⟩,
  ⟨5776140,5967078⟩,
  ⟨5767388,5958366⟩,
  ⟨5758846,5949868⟩,
  ⟨5750503,5941575⟩,
  ⟨5742350,5933476⟩,
  ⟨5734378,5925562⟩,
  ⟨5726579,5917824⟩,
  ⟨5718946,5910255⟩,
  ⟨5711471,5902847⟩,
  ⟨5704148,5895593⟩,
  ⟨5696970,5888488⟩,
  ⟨5689933,5881524⟩,
  ⟨5683029,5874695⟩,
  ⟨5676255,5867998⟩,
  ⟨5669604,5861426⟩,
  ⟨5663073,5854975⟩,
  ⟨5656658,5848640⟩,
  ⟨5650353,5842418⟩,
  ⟨5644155,5836303⟩,
  ⟨5638061,5830293⟩,
  ⟨5632067,5824383⟩,
  ⟨5626169,5818571⟩,
  ⟨5620365,5812853⟩,
  ⟨5614651,5807225⟩,
  ⟨5609025,5801686⟩,
  ⟨5603483,5796231⟩,
  ⟨5598024,5790859⟩
]

theorem screenA198400Block00032_00064 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00032 screenA198400Boundary00064 screenA198400Rows00032_00064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 32 screenA198400Rows00032_00064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows00064_00096 : List CellEndpoint := [
  ⟨5592644,5785567⟩,
  ⟨5587342,5780353⟩,
  ⟨5582115,5775214⟩,
  ⟨5576961,5770148⟩,
  ⟨5571878,5765153⟩,
  ⟨5566863,5760227⟩,
  ⟨5561916,5755368⟩,
  ⟨5557033,5750574⟩,
  ⟨5552214,5745843⟩,
  ⟨5547457,5741174⟩,
  ⟨5542760,5736565⟩,
  ⟨5538121,5732014⟩,
  ⟨5533539,5727521⟩,
  ⟨5529013,5723082⟩,
  ⟨5524541,5718698⟩,
  ⟨5520122,5714367⟩,
  ⟨5515755,5710087⟩,
  ⟨5511438,5705857⟩,
  ⟨5507170,5701676⟩,
  ⟨5502951,5697543⟩,
  ⟨5498778,5693457⟩,
  ⟨5494651,5689416⟩,
  ⟨5490569,5685420⟩,
  ⟨5486531,5681467⟩,
  ⟨5482535,5677558⟩,
  ⟨5478582,5673689⟩,
  ⟨5474670,5669862⟩,
  ⟨5470797,5666074⟩,
  ⟨5466965,5662326⟩,
  ⟨5463170,5658615⟩,
  ⟨5459414,5654943⟩,
  ⟨5455694,5651306⟩
]

theorem screenA198400Block00064_00096 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00064 screenA198400Boundary00096 screenA198400Rows00064_00096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 64 screenA198400Rows00064_00096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows00096_00128 : List CellEndpoint := [
  ⟨5452010,5647706⟩,
  ⟨5448362,5644141⟩,
  ⟨5444749,5640610⟩,
  ⟨5441170,5637113⟩,
  ⟨5437624,5633649⟩,
  ⟨5434111,5630218⟩,
  ⟨5430630,5626819⟩,
  ⟨5427181,5623451⟩,
  ⟨5423763,5620113⟩,
  ⟨5420375,5616806⟩,
  ⟨5417017,5613528⟩,
  ⟨5413688,5610279⟩,
  ⟨5410388,5607058⟩,
  ⟨5407116,5603866⟩,
  ⟨5403873,5600701⟩,
  ⟨5400656,5597563⟩,
  ⟨5397466,5594451⟩,
  ⟨5394303,5591366⟩,
  ⟨5391165,5588306⟩,
  ⟨5388053,5585271⟩,
  ⟨5384966,5582261⟩,
  ⟨5381903,5579275⟩,
  ⟨5378865,5576314⟩,
  ⟨5375851,5573375⟩,
  ⟨5372860,5570460⟩,
  ⟨5369892,5567568⟩,
  ⟨5366947,5564698⟩,
  ⟨5364024,5561850⟩,
  ⟨5361123,5559024⟩,
  ⟨5358244,5556219⟩,
  ⟨5355386,5553436⟩,
  ⟨5352550,5550672⟩
]

theorem screenA198400Block00096_00128 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00096 screenA198400Boundary00128 screenA198400Rows00096_00128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 96 screenA198400Rows00096_00128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows00128_00160 : List CellEndpoint := [
  ⟨5349733,5547930⟩,
  ⟨5346938,5545207⟩,
  ⟨5344162,5542504⟩,
  ⟨5341406,5539821⟩,
  ⟨5338670,5537157⟩,
  ⟨5335952,5534512⟩,
  ⟨5333254,5531885⟩,
  ⟨5330574,5529277⟩,
  ⟨5327913,5526687⟩,
  ⟨5325270,5524114⟩,
  ⟨5322644,5521560⟩,
  ⟨5320037,5519022⟩,
  ⟨5317446,5516502⟩,
  ⟨5314873,5513999⟩,
  ⟨5312317,5511512⟩,
  ⟨5309777,5509041⟩,
  ⟨5307254,5506587⟩,
  ⟨5304747,5504149⟩,
  ⟨5302256,5501727⟩,
  ⟨5299781,5499320⟩,
  ⟨5297321,5496928⟩,
  ⟨5294877,5494552⟩,
  ⟨5292448,5492190⟩,
  ⟨5290034,5489843⟩,
  ⟨5287635,5487511⟩,
  ⟨5285250,5485193⟩,
  ⟨5282880,5482890⟩,
  ⟨5280524,5480600⟩,
  ⟨5278182,5478324⟩,
  ⟨5275854,5476062⟩,
  ⟨5273540,5473813⟩,
  ⟨5271240,5471578⟩
]

theorem screenA198400Block00128_00160 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00128 screenA198400Boundary00160 screenA198400Rows00128_00160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 128 screenA198400Rows00128_00160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows00160_00192 : List CellEndpoint := [
  ⟨5268952,5469356⟩,
  ⟨5266678,5467146⟩,
  ⟨5264417,5464950⟩,
  ⟨5262170,5462766⟩,
  ⟨5259934,5460595⟩,
  ⟨5257712,5458436⟩,
  ⟨5255502,5456290⟩,
  ⟨5253304,5454156⟩,
  ⟨5251118,5452033⟩,
  ⟨5248945,5449923⟩,
  ⟨5246783,5447824⟩,
  ⟨5244633,5445736⟩,
  ⟨5242495,5443660⟩,
  ⟨5240368,5441596⟩,
  ⟨5238253,5439542⟩,
  ⟨5236149,5437500⟩,
  ⟨5234056,5435468⟩,
  ⟨5231974,5433448⟩,
  ⟨5229903,5431438⟩,
  ⟨5227843,5429438⟩,
  ⟨5225793,5427449⟩,
  ⟨5223754,5425471⟩,
  ⟨5221726,5423502⟩,
  ⟨5219708,5421544⟩,
  ⟨5217699,5419596⟩,
  ⟨5215701,5417657⟩,
  ⟨5213714,5415729⟩,
  ⟨5211735,5413810⟩,
  ⟨5209767,5411900⟩,
  ⟨5207809,5410001⟩,
  ⟨5205860,5408110⟩,
  ⟨5203920,5406229⟩
]

theorem screenA198400Block00160_00192 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00160 screenA198400Boundary00192 screenA198400Rows00160_00192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 160 screenA198400Rows00160_00192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows00192_00224 : List CellEndpoint := [
  ⟨5201990,5404357⟩,
  ⟨5200069,5402495⟩,
  ⟨5198158,5400641⟩,
  ⟨5196255,5398796⟩,
  ⟨5194362,5396960⟩,
  ⟨5192478,5395133⟩,
  ⟨5190602,5393314⟩,
  ⟨5188735,5391504⟩,
  ⟨5186877,5389703⟩,
  ⟨5185028,5387910⟩,
  ⟨5183187,5386125⟩,
  ⟨5181354,5384349⟩,
  ⟨5179530,5382581⟩,
  ⟨5177714,5380821⟩,
  ⟨5175906,5379069⟩,
  ⟨5174107,5377324⟩,
  ⟨5172315,5375588⟩,
  ⟨5170531,5373860⟩,
  ⟨5168756,5372139⟩,
  ⟨5166988,5370426⟩,
  ⟨5165228,5368721⟩,
  ⟨5163475,5367023⟩,
  ⟨5161731,5365332⟩,
  ⟨5159993,5363649⟩,
  ⟨5158264,5361973⟩,
  ⟨5156541,5360305⟩,
  ⟨5154826,5358643⟩,
  ⟨5153119,5356989⟩,
  ⟨5151418,5355342⟩,
  ⟨5149725,5353702⟩,
  ⟨5148038,5352068⟩,
  ⟨5146359,5350442⟩
]

theorem screenA198400Block00192_00224 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00192 screenA198400Boundary00224 screenA198400Rows00192_00224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 192 screenA198400Rows00192_00224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows00224_00256 : List CellEndpoint := [
  ⟨5144687,5348823⟩,
  ⟨5143022,5347210⟩,
  ⟨5141363,5345604⟩,
  ⟨5139711,5344004⟩,
  ⟨5138067,5342411⟩,
  ⟨5136428,5340825⟩,
  ⟨5134797,5339245⟩,
  ⟨5133171,5337672⟩,
  ⟨5131553,5336105⟩,
  ⟨5129941,5334544⟩,
  ⟨5128335,5332989⟩,
  ⟨5126736,5331441⟩,
  ⟨5125143,5329899⟩,
  ⟨5123556,5328363⟩,
  ⟨5121975,5326833⟩,
  ⟨5120401,5325309⟩,
  ⟨5118832,5323791⟩,
  ⟨5117270,5322279⟩,
  ⟨5115714,5320772⟩,
  ⟨5114163,5319272⟩,
  ⟨5112619,5317777⟩,
  ⟨5111080,5316288⟩,
  ⟨5109547,5314805⟩,
  ⟨5108020,5313327⟩,
  ⟨5106499,5311855⟩,
  ⟨5104983,5310389⟩,
  ⟨5103473,5308927⟩,
  ⟨5101969,5307472⟩,
  ⟨5100470,5306022⟩,
  ⟨5098977,5304577⟩,
  ⟨5097489,5303137⟩,
  ⟨5096006,5301703⟩
]

theorem screenA198400Block00224_00256 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00224 screenA198400Boundary00256 screenA198400Rows00224_00256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 224 screenA198400Rows00224_00256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows00256_00288 : List CellEndpoint := [
  ⟨5094529,5300274⟩,
  ⟨5093057,5298851⟩,
  ⟨5091591,5297432⟩,
  ⟨5090130,5296019⟩,
  ⟨5088674,5294610⟩,
  ⟨5087223,5293207⟩,
  ⟨5085777,5291809⟩,
  ⟨5084336,5290416⟩,
  ⟨5082901,5289027⟩,
  ⟨5081471,5287644⟩,
  ⟨5080045,5286265⟩,
  ⟨5078624,5284892⟩,
  ⟨5077209,5283523⟩,
  ⟨5075798,5282159⟩,
  ⟨5074392,5280799⟩,
  ⟨5072991,5279445⟩,
  ⟨5071595,5278095⟩,
  ⟨5070203,5276749⟩,
  ⟨5068817,5275408⟩,
  ⟨5067434,5274072⟩,
  ⟨5066057,5272741⟩,
  ⟨5064684,5271413⟩,
  ⟨5063316,5270091⟩,
  ⟨5061952,5268772⟩,
  ⟨5060593,5267458⟩,
  ⟨5059238,5266149⟩,
  ⟨5057888,5264844⟩,
  ⟨5056542,5263543⟩,
  ⟨5055201,5262246⟩,
  ⟨5053864,5260954⟩,
  ⟨5052531,5259666⟩,
  ⟨5051202,5258382⟩
]

theorem screenA198400Block00256_00288 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00256 screenA198400Boundary00288 screenA198400Rows00256_00288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 256 screenA198400Rows00256_00288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows00288_00320 : List CellEndpoint := [
  ⟨5049878,5257103⟩,
  ⟨5048558,5255827⟩,
  ⟨5047243,5254556⟩,
  ⟨5045931,5253288⟩,
  ⟨5044624,5252025⟩,
  ⟨5043321,5250766⟩,
  ⟨5042022,5249511⟩,
  ⟨5040727,5248259⟩,
  ⟨5039436,5247012⟩,
  ⟨5038149,5245769⟩,
  ⟨5036866,5244529⟩,
  ⟨5035587,5243294⟩,
  ⟨5034312,5242062⟩,
  ⟨5033041,5240834⟩,
  ⟨5031774,5239610⟩,
  ⟨5030511,5238390⟩,
  ⟨5029252,5237173⟩,
  ⟨5027996,5235960⟩,
  ⟨5026744,5234751⟩,
  ⟨5025496,5233546⟩,
  ⟨5024252,5232344⟩,
  ⟨5023012,5231146⟩,
  ⟨5021775,5229951⟩,
  ⟨5020542,5228761⟩,
  ⟨5019312,5227573⟩,
  ⟨5018087,5226389⟩,
  ⟨5016865,5225209⟩,
  ⟨5015646,5224032⟩,
  ⟨5014431,5222859⟩,
  ⟨5013220,5221689⟩,
  ⟨5012012,5220523⟩,
  ⟨5010807,5219360⟩
]

theorem screenA198400Block00288_00320 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00288 screenA198400Boundary00320 screenA198400Rows00288_00320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 288 screenA198400Rows00288_00320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows00320_00352 : List CellEndpoint := [
  ⟨5009607,5218200⟩,
  ⟨5008409,5217044⟩,
  ⟨5007215,5215891⟩,
  ⟨5006025,5214742⟩,
  ⟨5004837,5213596⟩,
  ⟨5003654,5212453⟩,
  ⟨5002473,5211313⟩,
  ⟨5001296,5210177⟩,
  ⟨5000123,5209044⟩,
  ⟨4998952,5207914⟩,
  ⟨4997785,5206787⟩,
  ⟨4996621,5205664⟩,
  ⟨4995461,5204543⟩,
  ⟨4994303,5203426⟩,
  ⟨4993149,5202312⟩,
  ⟨4991998,5201201⟩,
  ⟨4990850,5200093⟩,
  ⟨4989706,5198988⟩,
  ⟨4988564,5197887⟩,
  ⟨4987426,5196788⟩,
  ⟨4986290,5195692⟩,
  ⟨4985158,5194599⟩,
  ⟨4984029,5193510⟩,
  ⟨4982903,5192423⟩,
  ⟨4981780,5191339⟩,
  ⟨4980660,5190258⟩,
  ⟨4979543,5189180⟩,
  ⟨4978429,5188105⟩,
  ⟨4977318,5187033⟩,
  ⟨4976210,5185964⟩,
  ⟨4975104,5184898⟩,
  ⟨4974002,5183834⟩
]

theorem screenA198400Block00320_00352 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00320 screenA198400Boundary00352 screenA198400Rows00320_00352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 320 screenA198400Rows00320_00352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows00352_00384 : List CellEndpoint := [
  ⟨4972903,5182773⟩,
  ⟨4971806,5181715⟩,
  ⟨4970713,5180660⟩,
  ⟨4969622,5179608⟩,
  ⟨4968534,5178558⟩,
  ⟨4967449,5177511⟩,
  ⟨4966366,5176467⟩,
  ⟨4965287,5175426⟩,
  ⟨4964210,5174387⟩,
  ⟨4963136,5173351⟩,
  ⟨4962065,5172318⟩,
  ⟨4960996,5171287⟩,
  ⟨4959931,5170259⟩,
  ⟨4958868,5169233⟩,
  ⟨4957807,5168211⟩,
  ⟨4956749,5167190⟩,
  ⟨4955694,5166173⟩,
  ⟨4954642,5165158⟩,
  ⟨4953592,5164145⟩,
  ⟨4952545,5163135⟩,
  ⟨4951500,5162128⟩,
  ⟨4950458,5161123⟩,
  ⟨4949419,5160120⟩,
  ⟨4948382,5159121⟩,
  ⟨4947348,5158123⟩,
  ⟨4946316,5157128⟩,
  ⟨4945287,5156136⟩,
  ⟨4944260,5155146⟩,
  ⟨4943236,5154158⟩,
  ⟨4942215,5153173⟩,
  ⟨4941195,5152190⟩,
  ⟨4940179,5151210⟩
]

theorem screenA198400Block00352_00384 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00352 screenA198400Boundary00384 screenA198400Rows00352_00384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 352 screenA198400Rows00352_00384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows00384_00416 : List CellEndpoint := [
  ⟨4939164,5150232⟩,
  ⟨4938152,5149256⟩,
  ⟨4937143,5148283⟩,
  ⟨4936136,5147312⟩,
  ⟨4935131,5146343⟩,
  ⟨4934129,5145377⟩,
  ⟨4933129,5144413⟩,
  ⟨4932132,5143451⟩,
  ⟨4931136,5142492⟩,
  ⟨4930144,5141535⟩,
  ⟨4929153,5140580⟩,
  ⟨4928165,5139628⟩,
  ⟨4927179,5138677⟩,
  ⟨4926196,5137729⟩,
  ⟨4925214,5136783⟩,
  ⟨4924235,5135840⟩,
  ⟨4923259,5134898⟩,
  ⟨4922284,5133959⟩,
  ⟨4921312,5133022⟩,
  ⟨4920342,5132087⟩,
  ⟨4919374,5131154⟩,
  ⟨4918409,5130223⟩,
  ⟨4917445,5129295⟩,
  ⟨4916484,5128369⟩,
  ⟨4915525,5127444⟩,
  ⟨4914568,5126522⟩,
  ⟨4913614,5125602⟩,
  ⟨4912661,5124684⟩,
  ⟨4911711,5123768⟩,
  ⟨4910762,5122855⟩,
  ⟨4909816,5121943⟩,
  ⟨4908872,5121033⟩
]

theorem screenA198400Block00384_00416 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00384 screenA198400Boundary00416 screenA198400Rows00384_00416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 384 screenA198400Rows00384_00416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows00416_00448 : List CellEndpoint := [
  ⟨4907930,5120126⟩,
  ⟨4906991,5119220⟩,
  ⟨4906053,5118316⟩,
  ⟨4905117,5117415⟩,
  ⟨4904183,5116515⟩,
  ⟨4903252,5115618⟩,
  ⟨4902322,5114722⟩,
  ⟨4901395,5113828⟩,
  ⟨4900469,5112937⟩,
  ⟨4899546,5112047⟩,
  ⟨4898624,5111159⟩,
  ⟨4897705,5110273⟩,
  ⟨4896787,5109389⟩,
  ⟨4895872,5108507⟩,
  ⟨4894958,5107627⟩,
  ⟨4894047,5106749⟩,
  ⟨4893137,5105873⟩,
  ⟨4892229,5104998⟩,
  ⟨4891324,5104126⟩,
  ⟨4890420,5103255⟩,
  ⟨4889518,5102386⟩,
  ⟨4888618,5101520⟩,
  ⟨4887720,5100654⟩,
  ⟨4886823,5099791⟩,
  ⟨4885929,5098930⟩,
  ⟨4885037,5098070⟩,
  ⟨4884146,5097212⟩,
  ⟨4883257,5096356⟩,
  ⟨4882370,5095502⟩,
  ⟨4881485,5094650⟩,
  ⟨4880602,5093799⟩,
  ⟨4879721,5092950⟩
]

theorem screenA198400Block00416_00448 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00416 screenA198400Boundary00448 screenA198400Rows00416_00448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 416 screenA198400Rows00416_00448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows00448_00480 : List CellEndpoint := [
  ⟨4878841,5092103⟩,
  ⟨4877963,5091258⟩,
  ⟨4877087,5090414⟩,
  ⟨4876213,5089572⟩,
  ⟨4875341,5088732⟩,
  ⟨4874470,5087894⟩,
  ⟨4873601,5087057⟩,
  ⟨4872734,5086222⟩,
  ⟨4871869,5085389⟩,
  ⟨4871005,5084558⟩,
  ⟨4870144,5083728⟩,
  ⟨4869284,5082900⟩,
  ⟨4868425,5082073⟩,
  ⟨4867569,5081248⟩,
  ⟨4866714,5080425⟩,
  ⟨4865860,5079604⟩,
  ⟨4865009,5078784⟩,
  ⟨4864159,5077966⟩,
  ⟨4863311,5077149⟩,
  ⟨4862464,5076334⟩,
  ⟨4861620,5075521⟩,
  ⟨4860776,5074709⟩,
  ⟨4859935,5073899⟩,
  ⟨4859095,5073090⟩,
  ⟨4858257,5072283⟩,
  ⟨4857420,5071478⟩,
  ⟨4856585,5070674⟩,
  ⟨4855752,5069872⟩,
  ⟨4854920,5069072⟩,
  ⟨4854090,5068273⟩,
  ⟨4853262,5067475⟩,
  ⟨4852435,5066679⟩
]

theorem screenA198400Block00448_00480 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00448 screenA198400Boundary00480 screenA198400Rows00448_00480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 448 screenA198400Rows00448_00480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows00480_00512 : List CellEndpoint := [
  ⟨4851610,5065885⟩,
  ⟨4850786,5065092⟩,
  ⟨4849964,5064301⟩,
  ⟨4849143,5063511⟩,
  ⟨4848324,5062723⟩,
  ⟨4847507,5061936⟩,
  ⟨4846691,5061151⟩,
  ⟨4845877,5060367⟩,
  ⟨4845064,5059585⟩,
  ⟨4844253,5058804⟩,
  ⟨4843443,5058025⟩,
  ⟨4842635,5057247⟩,
  ⟨4841828,5056470⟩,
  ⟨4841023,5055696⟩,
  ⟨4840219,5054922⟩,
  ⟨4839417,5054150⟩,
  ⟨4838616,5053380⟩,
  ⟨4837817,5052611⟩,
  ⟨4837019,5051843⟩,
  ⟨4836223,5051077⟩,
  ⟨4835428,5050312⟩,
  ⟨4834635,5049549⟩,
  ⟨4833843,5048787⟩,
  ⟨4833053,5048026⟩,
  ⟨4832264,5047267⟩,
  ⟨4831476,5046509⟩,
  ⟨4830690,5045753⟩,
  ⟨4829906,5044998⟩,
  ⟨4829122,5044245⟩,
  ⟨4828341,5043492⟩,
  ⟨4827560,5042742⟩,
  ⟨4826781,5041992⟩
]

theorem screenA198400Block00480_00512 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00480 screenA198400Boundary00512 screenA198400Rows00480_00512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 480 screenA198400Rows00480_00512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows00000_00064 : List CellEndpoint := screenA198400Rows00000_00032++screenA198400Rows00032_00064
theorem screenA198400Block00000_00064 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00000 screenA198400Boundary00064 screenA198400Rows00000_00064 :=
  screenA198400Block00000_00032.append screenA198400Block00032_00064

def screenA198400Rows00064_00128 : List CellEndpoint := screenA198400Rows00064_00096++screenA198400Rows00096_00128
theorem screenA198400Block00064_00128 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00064 screenA198400Boundary00128 screenA198400Rows00064_00128 :=
  screenA198400Block00064_00096.append screenA198400Block00096_00128

def screenA198400Rows00000_00128 : List CellEndpoint := screenA198400Rows00000_00064++screenA198400Rows00064_00128
theorem screenA198400Block00000_00128 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00000 screenA198400Boundary00128 screenA198400Rows00000_00128 :=
  screenA198400Block00000_00064.append screenA198400Block00064_00128

def screenA198400Rows00128_00192 : List CellEndpoint := screenA198400Rows00128_00160++screenA198400Rows00160_00192
theorem screenA198400Block00128_00192 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00128 screenA198400Boundary00192 screenA198400Rows00128_00192 :=
  screenA198400Block00128_00160.append screenA198400Block00160_00192

def screenA198400Rows00192_00256 : List CellEndpoint := screenA198400Rows00192_00224++screenA198400Rows00224_00256
theorem screenA198400Block00192_00256 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00192 screenA198400Boundary00256 screenA198400Rows00192_00256 :=
  screenA198400Block00192_00224.append screenA198400Block00224_00256

def screenA198400Rows00128_00256 : List CellEndpoint := screenA198400Rows00128_00192++screenA198400Rows00192_00256
theorem screenA198400Block00128_00256 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00128 screenA198400Boundary00256 screenA198400Rows00128_00256 :=
  screenA198400Block00128_00192.append screenA198400Block00192_00256

def screenA198400Rows00000_00256 : List CellEndpoint := screenA198400Rows00000_00128++screenA198400Rows00128_00256
theorem screenA198400Block00000_00256 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00000 screenA198400Boundary00256 screenA198400Rows00000_00256 :=
  screenA198400Block00000_00128.append screenA198400Block00128_00256

def screenA198400Rows00256_00320 : List CellEndpoint := screenA198400Rows00256_00288++screenA198400Rows00288_00320
theorem screenA198400Block00256_00320 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00256 screenA198400Boundary00320 screenA198400Rows00256_00320 :=
  screenA198400Block00256_00288.append screenA198400Block00288_00320

def screenA198400Rows00320_00384 : List CellEndpoint := screenA198400Rows00320_00352++screenA198400Rows00352_00384
theorem screenA198400Block00320_00384 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00320 screenA198400Boundary00384 screenA198400Rows00320_00384 :=
  screenA198400Block00320_00352.append screenA198400Block00352_00384

def screenA198400Rows00256_00384 : List CellEndpoint := screenA198400Rows00256_00320++screenA198400Rows00320_00384
theorem screenA198400Block00256_00384 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00256 screenA198400Boundary00384 screenA198400Rows00256_00384 :=
  screenA198400Block00256_00320.append screenA198400Block00320_00384

def screenA198400Rows00384_00448 : List CellEndpoint := screenA198400Rows00384_00416++screenA198400Rows00416_00448
theorem screenA198400Block00384_00448 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00384 screenA198400Boundary00448 screenA198400Rows00384_00448 :=
  screenA198400Block00384_00416.append screenA198400Block00416_00448

def screenA198400Rows00448_00512 : List CellEndpoint := screenA198400Rows00448_00480++screenA198400Rows00480_00512
theorem screenA198400Block00448_00512 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00448 screenA198400Boundary00512 screenA198400Rows00448_00512 :=
  screenA198400Block00448_00480.append screenA198400Block00480_00512

def screenA198400Rows00384_00512 : List CellEndpoint := screenA198400Rows00384_00448++screenA198400Rows00448_00512
theorem screenA198400Block00384_00512 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00384 screenA198400Boundary00512 screenA198400Rows00384_00512 :=
  screenA198400Block00384_00448.append screenA198400Block00448_00512

def screenA198400Rows00256_00512 : List CellEndpoint := screenA198400Rows00256_00384++screenA198400Rows00384_00512
theorem screenA198400Block00256_00512 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00256 screenA198400Boundary00512 screenA198400Rows00256_00512 :=
  screenA198400Block00256_00384.append screenA198400Block00384_00512

def screenA198400Rows00000_00512 : List CellEndpoint := screenA198400Rows00000_00256++screenA198400Rows00256_00512
theorem screenA198400Block00000_00512 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00000 screenA198400Boundary00512 screenA198400Rows00000_00512 :=
  screenA198400Block00000_00256.append screenA198400Block00256_00512

end V8.RealModel.ScreenGrid
