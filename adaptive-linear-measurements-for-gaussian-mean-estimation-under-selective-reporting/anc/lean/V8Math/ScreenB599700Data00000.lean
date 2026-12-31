import V8Math.ScreenB599700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB599700Rows00000_00032 : List CellEndpoint := [
  ⟨7061309,8000000⟩,
  ⟨6866110,7212389⟩,
  ⟨6749411,7021235⟩,
  ⟨6665422,6907058⟩,
  ⟨6599570,6824934⟩,
  ⟨6545293,6760573⟩,
  ⟨6499065,6707547⟩,
  ⟨6458763,6662398⟩,
  ⟨6423014,6623049⟩,
  ⟨6390874,6588154⟩,
  ⟨6361665,6556789⟩,
  ⟨6334887,6528291⟩,
  ⟨6310159,6502170⟩,
  ⟨6287180,6478052⟩,
  ⟨6265716,6455646⟩,
  ⟨6245573,6434719⟩,
  ⟨6226596,6415083⟩,
  ⟨6208653,6396587⟩,
  ⟨6191634,6379100⟩,
  ⟨6175448,6362517⟩,
  ⟨6160013,6346747⟩,
  ⟨6145263,6331711⟩,
  ⟨6131136,6317344⟩,
  ⟨6117582,6303585⟩,
  ⟨6104554,6290386⟩,
  ⟨6092013,6277700⟩,
  ⟨6079921,6265489⟩,
  ⟨6068248,6253718⟩,
  ⟨6056964,6242354⟩,
  ⟨6046043,6231371⟩,
  ⟨6035463,6220742⟩,
  ⟨6025201,6210445⟩
]

theorem screenB599700Block00000_00032 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00000 screenB599700Boundary00032 screenB599700Rows00000_00032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 0 screenB599700Rows00000_00032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows00032_00064 : List CellEndpoint := [
  ⟨6015240,6200460⟩,
  ⟨6005561,6190768⟩,
  ⟨5996149,6181351⟩,
  ⟨5986988,6172193⟩,
  ⟨5978065,6163282⟩,
  ⟨5969368,6154603⟩,
  ⟨5960886,6146144⟩,
  ⟨5952607,6137894⟩,
  ⟨5944522,6129842⟩,
  ⟨5936622,6121980⟩,
  ⟨5928898,6114298⟩,
  ⟨5921342,6106788⟩,
  ⟨5913947,6099443⟩,
  ⟨5906707,6092254⟩,
  ⟨5899614,6085215⟩,
  ⟨5892662,6078320⟩,
  ⟨5885846,6071563⟩,
  ⟨5879161,6064938⟩,
  ⟨5872601,6058441⟩,
  ⟨5866162,6052066⟩,
  ⟨5859838,6045808⟩,
  ⟨5853627,6039664⟩,
  ⟨5847524,6033629⟩,
  ⟨5841524,6027698⟩,
  ⟨5835625,6021870⟩,
  ⟨5829824,6016139⟩,
  ⟨5824116,6010503⟩,
  ⟨5818499,6004958⟩,
  ⟨5812969,5999502⟩,
  ⟨5807525,5994131⟩,
  ⟨5802163,5988843⟩,
  ⟨5796881,5983636⟩
]

theorem screenB599700Block00032_00064 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00032 screenB599700Boundary00064 screenB599700Rows00032_00064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 32 screenB599700Rows00032_00064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows00064_00096 : List CellEndpoint := [
  ⟨5791676,5978506⟩,
  ⟨5786547,5973452⟩,
  ⟨5781490,5968471⟩,
  ⟨5776504,5963561⟩,
  ⟨5771588,5958719⟩,
  ⟨5766737,5953945⟩,
  ⟨5761952,5949236⟩,
  ⟨5757230,5944591⟩,
  ⟨5752570,5940007⟩,
  ⟨5747970,5935483⟩,
  ⟨5743428,5931017⟩,
  ⟨5738942,5926608⟩,
  ⟨5734513,5922254⟩,
  ⟨5730137,5917955⟩,
  ⟨5725813,5913708⟩,
  ⟨5721541,5909512⟩,
  ⟨5717320,5905366⟩,
  ⟨5713147,5901269⟩,
  ⟨5709022,5897220⟩,
  ⟨5704943,5893217⟩,
  ⟨5700910,5889259⟩,
  ⟨5696922,5885346⟩,
  ⟨5692977,5881476⟩,
  ⟨5689074,5877649⟩,
  ⟨5685214,5873863⟩,
  ⟨5681393,5870117⟩,
  ⟨5677613,5866411⟩,
  ⟨5673872,5862744⟩,
  ⟨5670169,5859115⟩,
  ⟨5666503,5855523⟩,
  ⟨5662874,5851967⟩,
  ⟨5659280,5848447⟩
]

theorem screenB599700Block00064_00096 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00064 screenB599700Boundary00096 screenB599700Rows00064_00096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 64 screenB599700Rows00064_00096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows00096_00128 : List CellEndpoint := [
  ⟨5655722,5844962⟩,
  ⟨5652198,5841511⟩,
  ⟨5648708,5838093⟩,
  ⟨5645251,5834708⟩,
  ⟨5641826,5831356⟩,
  ⟨5638434,5828035⟩,
  ⟨5635072,5824745⟩,
  ⟨5631741,5821485⟩,
  ⟨5628440,5818255⟩,
  ⟨5625168,5815054⟩,
  ⟨5621926,5811882⟩,
  ⟨5618712,5808739⟩,
  ⟨5615526,5805622⟩,
  ⟨5612367,5802533⟩,
  ⟨5609235,5799471⟩,
  ⟨5606129,5796435⟩,
  ⟨5603050,5793425⟩,
  ⟨5599996,5790439⟩,
  ⟨5596967,5787479⟩,
  ⟨5593963,5784543⟩,
  ⟨5590984,5781632⟩,
  ⟨5588028,5778744⟩,
  ⟨5585095,5775879⟩,
  ⟨5582186,5773037⟩,
  ⟨5579299,5770217⟩,
  ⟨5576435,5767419⟩,
  ⟨5573593,5764644⟩,
  ⟨5570772,5761889⟩,
  ⟨5567973,5759156⟩,
  ⟨5565195,5756444⟩,
  ⟨5562437,5753752⟩,
  ⟨5559700,5751080⟩
]

theorem screenB599700Block00096_00128 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00096 screenB599700Boundary00128 screenB599700Rows00096_00128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 96 screenB599700Rows00096_00128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows00128_00160 : List CellEndpoint := [
  ⟨5556983,5748427⟩,
  ⟨5554286,5745795⟩,
  ⟨5551608,5743181⟩,
  ⟨5548949,5740586⟩,
  ⟨5546309,5738011⟩,
  ⟨5543688,5735453⟩,
  ⟨5541085,5732913⟩,
  ⟨5538500,5730392⟩,
  ⟨5535933,5727888⟩,
  ⟨5533383,5725401⟩,
  ⟨5530851,5722931⟩,
  ⟨5528336,5720478⟩,
  ⟨5525837,5718042⟩,
  ⟨5523356,5715622⟩,
  ⟨5520890,5713218⟩,
  ⟨5518441,5710830⟩,
  ⟨5516008,5708458⟩,
  ⟨5513590,5706102⟩,
  ⟨5511188,5703760⟩,
  ⟨5508801,5701434⟩,
  ⟨5506430,5699122⟩,
  ⟨5504073,5696826⟩,
  ⟨5501731,5694544⟩,
  ⟨5499403,5692276⟩,
  ⟨5497090,5690022⟩,
  ⟨5494791,5687782⟩,
  ⟨5492506,5685556⟩,
  ⟨5490235,5683343⟩,
  ⟨5487978,5681144⟩,
  ⟨5485734,5678958⟩,
  ⟨5483503,5676786⟩,
  ⟨5481285,5674626⟩
]

theorem screenB599700Block00128_00160 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00128 screenB599700Boundary00160 screenB599700Rows00128_00160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 128 screenB599700Rows00128_00160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows00160_00192 : List CellEndpoint := [
  ⟨5479080,5672479⟩,
  ⟨5476889,5670344⟩,
  ⟨5474709,5668222⟩,
  ⟨5472543,5666113⟩,
  ⟨5470389,5664015⟩,
  ⟨5468246,5661930⟩,
  ⟨5466116,5659856⟩,
  ⟨5463998,5657795⟩,
  ⟨5461892,5655744⟩,
  ⟨5459798,5653706⟩,
  ⟨5457715,5651678⟩,
  ⟨5455643,5649662⟩,
  ⟨5453583,5647657⟩,
  ⟨5451533,5645663⟩,
  ⟨5449495,5643679⟩,
  ⟨5447468,5641707⟩,
  ⟨5445451,5639745⟩,
  ⟨5443446,5637793⟩,
  ⟨5441450,5635852⟩,
  ⟨5439465,5633921⟩,
  ⟨5437491,5632000⟩,
  ⟨5435527,5630089⟩,
  ⟨5433572,5628189⟩,
  ⟨5431628,5626297⟩,
  ⟨5429694,5624416⟩,
  ⟨5427769,5622544⟩,
  ⟨5425854,5620682⟩,
  ⟨5423949,5618829⟩,
  ⟨5422053,5616986⟩,
  ⟨5420167,5615152⟩,
  ⟨5418290,5613326⟩,
  ⟨5416422,5611510⟩
]

theorem screenB599700Block00160_00192 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00160 screenB599700Boundary00192 screenB599700Rows00160_00192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 160 screenB599700Rows00160_00192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows00192_00224 : List CellEndpoint := [
  ⟨5414563,5609703⟩,
  ⟨5412713,5607905⟩,
  ⟨5410872,5606115⟩,
  ⟨5409040,5604334⟩,
  ⟨5407217,5602562⟩,
  ⟨5405402,5600798⟩,
  ⟨5403596,5599042⟩,
  ⟨5401798,5597295⟩,
  ⟨5400009,5595556⟩,
  ⟨5398228,5593826⟩,
  ⟨5396456,5592103⟩,
  ⟨5394691,5590388⟩,
  ⟨5392935,5588682⟩,
  ⟨5391186,5586983⟩,
  ⟨5389446,5585292⟩,
  ⟨5387713,5583608⟩,
  ⟨5385988,5581933⟩,
  ⟨5384271,5580264⟩,
  ⟨5382562,5578604⟩,
  ⟨5380860,5576951⟩,
  ⟨5379166,5575305⟩,
  ⟨5377479,5573666⟩,
  ⟨5375799,5572035⟩,
  ⟨5374127,5570411⟩,
  ⟨5372462,5568793⟩,
  ⟨5370804,5567183⟩,
  ⟨5369154,5565580⟩,
  ⟨5367510,5563984⟩,
  ⟨5365873,5562395⟩,
  ⟨5364243,5560812⟩,
  ⟨5362621,5559236⟩,
  ⟨5361005,5557667⟩
]

theorem screenB599700Block00192_00224 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00192 screenB599700Boundary00224 screenB599700Rows00192_00224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 192 screenB599700Rows00192_00224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows00224_00256 : List CellEndpoint := [
  ⟨5359395,5556104⟩,
  ⟨5357793,5554548⟩,
  ⟨5356196,5552999⟩,
  ⟨5354607,5551456⟩,
  ⟨5353024,5549919⟩,
  ⟨5351448,5548388⟩,
  ⟨5349877,5546864⟩,
  ⟨5348314,5545346⟩,
  ⟨5346756,5543835⟩,
  ⟨5345205,5542329⟩,
  ⟨5343660,5540829⟩,
  ⟨5342121,5539336⟩,
  ⟨5340589,5537848⟩,
  ⟨5339062,5536367⟩,
  ⟨5337541,5534891⟩,
  ⟨5336026,5533421⟩,
  ⟨5334517,5531957⟩,
  ⟨5333014,5530498⟩,
  ⟨5331517,5529045⟩,
  ⟨5330026,5527598⟩,
  ⟨5328540,5526156⟩,
  ⟨5327060,5524720⟩,
  ⟨5325585,5523290⟩,
  ⟨5324116,5521865⟩,
  ⟨5322653,5520445⟩,
  ⟨5321195,5519031⟩,
  ⟨5319743,5517622⟩,
  ⟨5318296,5516218⟩,
  ⟨5316854,5514820⟩,
  ⟨5315418,5513426⟩,
  ⟨5313987,5512038⟩,
  ⟨5312561,5510655⟩
]

theorem screenB599700Block00224_00256 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00224 screenB599700Boundary00256 screenB599700Rows00224_00256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 224 screenB599700Rows00224_00256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows00256_00288 : List CellEndpoint := [
  ⟨5311140,5509277⟩,
  ⟨5309725,5507905⟩,
  ⟨5308315,5506537⟩,
  ⟨5306909,5505174⟩,
  ⟨5305509,5503816⟩,
  ⟨5304114,5502463⟩,
  ⟨5302724,5501115⟩,
  ⟨5301338,5499772⟩,
  ⟨5299958,5498433⟩,
  ⟨5298582,5497099⟩,
  ⟨5297212,5495770⟩,
  ⟨5295846,5494446⟩,
  ⟨5294485,5493126⟩,
  ⟨5293128,5491811⟩,
  ⟨5291777,5490501⟩,
  ⟨5290430,5489195⟩,
  ⟨5289087,5487893⟩,
  ⟨5287749,5486596⟩,
  ⟨5286416,5485304⟩,
  ⟨5285087,5484016⟩,
  ⟨5283763,5482732⟩,
  ⟨5282443,5481453⟩,
  ⟨5281128,5480178⟩,
  ⟨5279817,5478907⟩,
  ⟨5278510,5477641⟩,
  ⟨5277208,5476378⟩,
  ⟨5275910,5475120⟩,
  ⟨5274616,5473867⟩,
  ⟨5273327,5472617⟩,
  ⟨5272042,5471372⟩,
  ⟨5270760,5470130⟩,
  ⟨5269484,5468893⟩
]

theorem screenB599700Block00256_00288 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00256 screenB599700Boundary00288 screenB599700Rows00256_00288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 256 screenB599700Rows00256_00288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows00288_00320 : List CellEndpoint := [
  ⟨5268211,5467660⟩,
  ⟨5266942,5466430⟩,
  ⟨5265678,5465205⟩,
  ⟨5264417,5463984⟩,
  ⟨5263161,5462766⟩,
  ⟨5261908,5461553⟩,
  ⟨5260660,5460343⟩,
  ⟨5259415,5459137⟩,
  ⟨5258175,5457935⟩,
  ⟨5256938,5456737⟩,
  ⟨5255705,5455543⟩,
  ⟨5254476,5454352⟩,
  ⟨5253251,5453165⟩,
  ⟨5252030,5451982⟩,
  ⟨5250812,5450803⟩,
  ⟨5249598,5449627⟩,
  ⟨5248388,5448455⟩,
  ⟨5247182,5447286⟩,
  ⟨5245979,5446121⟩,
  ⟨5244780,5444960⟩,
  ⟨5243585,5443802⟩,
  ⟨5242393,5442648⟩,
  ⟨5241204,5441497⟩,
  ⟨5240020,5440350⟩,
  ⟨5238839,5439206⟩,
  ⟨5237661,5438065⟩,
  ⟨5236487,5436928⟩,
  ⟨5235316,5435795⟩,
  ⟨5234149,5434664⟩,
  ⟨5232985,5433537⟩,
  ⟨5231825,5432414⟩,
  ⟨5230668,5431293⟩
]

theorem screenB599700Block00288_00320 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00288 screenB599700Boundary00320 screenB599700Rows00288_00320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 288 screenB599700Rows00288_00320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows00320_00352 : List CellEndpoint := [
  ⟨5229514,5430176⟩,
  ⟨5228364,5429063⟩,
  ⟨5227217,5427952⟩,
  ⟨5226073,5426845⟩,
  ⟨5224933,5425741⟩,
  ⟨5223796,5424640⟩,
  ⟨5222662,5423542⟩,
  ⟨5221532,5422448⟩,
  ⟨5220404,5421356⟩,
  ⟨5219280,5420268⟩,
  ⟨5218159,5419183⟩,
  ⟨5217041,5418101⟩,
  ⟨5215927,5417022⟩,
  ⟨5214815,5415946⟩,
  ⟨5213707,5414873⟩,
  ⟨5212601,5413803⟩,
  ⟨5211499,5412736⟩,
  ⟨5210400,5411672⟩,
  ⟨5209303,5410611⟩,
  ⟨5208210,5409553⟩,
  ⟨5207120,5408498⟩,
  ⟨5206033,5407445⟩,
  ⟨5204948,5406396⟩,
  ⟨5203867,5405350⟩,
  ⟨5202789,5404306⟩,
  ⟨5201713,5403265⟩,
  ⟨5200641,5402227⟩,
  ⟨5199571,5401192⟩,
  ⟨5198504,5400160⟩,
  ⟨5197440,5399130⟩,
  ⟨5196379,5398103⟩,
  ⟨5195320,5397079⟩
]

theorem screenB599700Block00320_00352 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00320 screenB599700Boundary00352 screenB599700Rows00320_00352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 320 screenB599700Rows00320_00352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows00352_00384 : List CellEndpoint := [
  ⟨5194265,5396058⟩,
  ⟨5193212,5395039⟩,
  ⟨5192162,5394023⟩,
  ⟨5191115,5393010⟩,
  ⟨5190070,5391999⟩,
  ⟨5189029,5390991⟩,
  ⟨5187989,5389986⟩,
  ⟨5186953,5388983⟩,
  ⟨5185919,5387983⟩,
  ⟨5184888,5386986⟩,
  ⟨5183860,5385991⟩,
  ⟨5182834,5384999⟩,
  ⟨5181811,5384009⟩,
  ⟨5180791,5383022⟩,
  ⟨5179773,5382037⟩,
  ⟨5178757,5381055⟩,
  ⟨5177745,5380076⟩,
  ⟨5176735,5379098⟩,
  ⟨5175727,5378124⟩,
  ⟨5174722,5377152⟩,
  ⟨5173719,5376182⟩,
  ⟨5172719,5375214⟩,
  ⟨5171721,5374250⟩,
  ⟨5170726,5373287⟩,
  ⟨5169734,5372327⟩,
  ⟨5168743,5371369⟩,
  ⟨5167756,5370414⟩,
  ⟨5166770,5369461⟩,
  ⟨5165787,5368511⟩,
  ⟨5164807,5367562⟩,
  ⟨5163829,5366616⟩,
  ⟨5162853,5365673⟩
]

theorem screenB599700Block00352_00384 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00352 screenB599700Boundary00384 screenB599700Rows00352_00384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 352 screenB599700Rows00352_00384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows00384_00416 : List CellEndpoint := [
  ⟨5161879,5364732⟩,
  ⟨5160908,5363793⟩,
  ⟨5159940,5362856⟩,
  ⟨5158973,5361921⟩,
  ⟨5158009,5360989⟩,
  ⟨5157048,5360059⟩,
  ⟨5156088,5359132⟩,
  ⟨5155131,5358206⟩,
  ⟨5154176,5357283⟩,
  ⟨5153223,5356362⟩,
  ⟨5152273,5355443⟩,
  ⟨5151325,5354526⟩,
  ⟨5150379,5353612⟩,
  ⟨5149435,5352700⟩,
  ⟨5148494,5351789⟩,
  ⟨5147554,5350881⟩,
  ⟨5146617,5349975⟩,
  ⟨5145682,5349072⟩,
  ⟨5144750,5348170⟩,
  ⟨5143819,5347270⟩,
  ⟨5142891,5346373⟩,
  ⟨5141964,5345477⟩,
  ⟨5141040,5344584⟩,
  ⟨5140118,5343693⟩,
  ⟨5139198,5342803⟩,
  ⟨5138280,5341916⟩,
  ⟨5137364,5341031⟩,
  ⟨5136450,5340148⟩,
  ⟨5135539,5339267⟩,
  ⟨5134629,5338387⟩,
  ⟨5133722,5337510⟩,
  ⟨5132816,5336635⟩
]

theorem screenB599700Block00384_00416 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00384 screenB599700Boundary00416 screenB599700Rows00384_00416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 384 screenB599700Rows00384_00416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows00416_00448 : List CellEndpoint := [
  ⟨5131912,5335762⟩,
  ⟨5131011,5334890⟩,
  ⟨5130111,5334021⟩,
  ⟨5129214,5333154⟩,
  ⟨5128318,5332288⟩,
  ⟨5127425,5331425⟩,
  ⟨5126533,5330563⟩,
  ⟨5125644,5329704⟩,
  ⟨5124756,5328846⟩,
  ⟨5123870,5327990⟩,
  ⟨5122987,5327136⟩,
  ⟨5122105,5326284⟩,
  ⟨5121225,5325434⟩,
  ⟨5120347,5324585⟩,
  ⟨5119471,5323739⟩,
  ⟨5118596,5322894⟩,
  ⟨5117724,5322051⟩,
  ⟨5116853,5321210⟩,
  ⟨5115985,5320371⟩,
  ⟨5115118,5319533⟩,
  ⟨5114253,5318698⟩,
  ⟨5113390,5317864⟩,
  ⟨5112529,5317032⟩,
  ⟨5111669,5316201⟩,
  ⟨5110812,5315373⟩,
  ⟨5109956,5314546⟩,
  ⟨5109102,5313721⟩,
  ⟨5108250,5312898⟩,
  ⟨5107399,5312076⟩,
  ⟨5106551,5311257⟩,
  ⟨5105704,5310438⟩,
  ⟨5104859,5309622⟩
]

theorem screenB599700Block00416_00448 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00416 screenB599700Boundary00448 screenB599700Rows00416_00448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 416 screenB599700Rows00416_00448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows00448_00480 : List CellEndpoint := [
  ⟨5104015,5308807⟩,
  ⟨5103174,5307994⟩,
  ⟨5102334,5307183⟩,
  ⟨5101496,5306374⟩,
  ⟨5100659,5305566⟩,
  ⟨5099825,5304760⟩,
  ⟨5098992,5303955⟩,
  ⟨5098160,5303152⟩,
  ⟨5097331,5302351⟩,
  ⟨5096503,5301551⟩,
  ⟨5095677,5300753⟩,
  ⟨5094852,5299957⟩,
  ⟨5094029,5299162⟩,
  ⟨5093208,5298369⟩,
  ⟨5092388,5297577⟩,
  ⟨5091571,5296788⟩,
  ⟨5090754,5295999⟩,
  ⟨5089940,5295212⟩,
  ⟨5089127,5294427⟩,
  ⟨5088315,5293644⟩,
  ⟨5087505,5292862⟩,
  ⟨5086697,5292081⟩,
  ⟨5085891,5291302⟩,
  ⟨5085086,5290525⟩,
  ⟨5084282,5289749⟩,
  ⟨5083480,5288975⟩,
  ⟨5082680,5288202⟩,
  ⟨5081881,5287431⟩,
  ⟨5081084,5286661⟩,
  ⟨5080289,5285893⟩,
  ⟨5079495,5285126⟩,
  ⟨5078702,5284361⟩
]

theorem screenB599700Block00448_00480 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00448 screenB599700Boundary00480 screenB599700Rows00448_00480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 448 screenB599700Rows00448_00480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows00480_00512 : List CellEndpoint := [
  ⟨5077911,5283598⟩,
  ⟨5077122,5282835⟩,
  ⟨5076334,5282075⟩,
  ⟨5075547,5281315⟩,
  ⟨5074762,5280558⟩,
  ⟨5073979,5279801⟩,
  ⟨5073197,5279046⟩,
  ⟨5072417,5278293⟩,
  ⟨5071638,5277541⟩,
  ⟨5070860,5276790⟩,
  ⟨5070084,5276041⟩,
  ⟨5069310,5275294⟩,
  ⟨5068537,5274547⟩,
  ⟨5067765,5273803⟩,
  ⟨5066995,5273059⟩,
  ⟨5066226,5272317⟩,
  ⟨5065459,5271577⟩,
  ⟨5064693,5270837⟩,
  ⟨5063929,5270099⟩,
  ⟨5063166,5269363⟩,
  ⟨5062404,5268628⟩,
  ⟨5061644,5267894⟩,
  ⟨5060886,5267162⟩,
  ⟨5060128,5266431⟩,
  ⟨5059372,5265701⟩,
  ⟨5058618,5264973⟩,
  ⟨5057865,5264246⟩,
  ⟨5057113,5263521⟩,
  ⟨5056363,5262796⟩,
  ⟨5055613,5262073⟩,
  ⟨5054866,5261352⟩,
  ⟨5054120,5260632⟩
]

theorem screenB599700Block00480_00512 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00480 screenB599700Boundary00512 screenB599700Rows00480_00512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 480 screenB599700Rows00480_00512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows00512_00544 : List CellEndpoint := [
  ⟨5053375,5259913⟩,
  ⟨5052631,5259195⟩,
  ⟨5051889,5258479⟩,
  ⟨5051148,5257764⟩,
  ⟨5050408,5257050⟩,
  ⟨5049670,5256337⟩,
  ⟨5048933,5255626⟩,
  ⟨5048197,5254916⟩,
  ⟨5047463,5254208⟩,
  ⟨5046730,5253501⟩,
  ⟨5045998,5252794⟩,
  ⟨5045268,5252090⟩,
  ⟨5044539,5251386⟩,
  ⟨5043811,5250684⟩,
  ⟨5043085,5249983⟩,
  ⟨5042359,5249283⟩,
  ⟨5041635,5248584⟩,
  ⟨5040913,5247887⟩,
  ⟨5040191,5247191⟩,
  ⟨5039471,5246496⟩,
  ⟨5038752,5245803⟩,
  ⟨5038034,5245110⟩,
  ⟨5037318,5244419⟩,
  ⟨5036603,5243729⟩,
  ⟨5035889,5243040⟩,
  ⟨5035176,5242353⟩,
  ⟨5034465,5241666⟩,
  ⟨5033754,5240981⟩,
  ⟨5033045,5240297⟩,
  ⟨5032338,5239614⟩,
  ⟨5031631,5238932⟩,
  ⟨5030926,5238252⟩
]

theorem screenB599700Block00512_00544 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00512 screenB599700Boundary00544 screenB599700Rows00512_00544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 512 screenB599700Rows00512_00544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows00544_00576 : List CellEndpoint := [
  ⟨5030221,5237573⟩,
  ⟨5029518,5236894⟩,
  ⟨5028817,5236217⟩,
  ⟨5028116,5235542⟩,
  ⟨5027417,5234867⟩,
  ⟨5026718,5234193⟩,
  ⟨5026021,5233521⟩,
  ⟨5025326,5232850⟩,
  ⟨5024631,5232180⟩,
  ⟨5023937,5231511⟩,
  ⟨5023245,5230843⟩,
  ⟨5022554,5230176⟩,
  ⟨5021864,5229510⟩,
  ⟨5021175,5228846⟩,
  ⟨5020487,5228183⟩,
  ⟨5019800,5227520⟩,
  ⟨5019115,5226859⟩,
  ⟨5018430,5226199⟩,
  ⟨5017747,5225540⟩,
  ⟨5017065,5224882⟩,
  ⟨5016384,5224225⟩,
  ⟨5015704,5223570⟩,
  ⟨5015025,5222915⟩,
  ⟨5014348,5222262⟩,
  ⟨5013671,5221609⟩,
  ⟨5012996,5220958⟩,
  ⟨5012321,5220307⟩,
  ⟨5011648,5219658⟩,
  ⟨5010976,5219010⟩,
  ⟨5010305,5218363⟩,
  ⟨5009635,5217717⟩,
  ⟨5008966,5217072⟩
]

theorem screenB599700Block00544_00576 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00544 screenB599700Boundary00576 screenB599700Rows00544_00576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 544 screenB599700Rows00544_00576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows00576_00608 : List CellEndpoint := [
  ⟨5008298,5216428⟩,
  ⟨5007632,5215785⟩,
  ⟨5006966,5215143⟩,
  ⟨5006301,5214502⟩,
  ⟨5005638,5213862⟩,
  ⟨5004975,5213223⟩,
  ⟨5004314,5212585⟩,
  ⟨5003653,5211949⟩,
  ⟨5002994,5211313⟩,
  ⟨5002336,5210678⟩,
  ⟨5001679,5210045⟩,
  ⟨5001022,5209412⟩,
  ⟨5000367,5208780⟩,
  ⟨4999713,5208149⟩,
  ⟨4999060,5207520⟩,
  ⟨4998408,5206891⟩,
  ⟨4997757,5206263⟩,
  ⟨4997107,5205637⟩,
  ⟨4996458,5205011⟩,
  ⟨4995810,5204386⟩,
  ⟨4995163,5203762⟩,
  ⟨4994517,5203139⟩,
  ⟨4993872,5202518⟩,
  ⟨4993228,5201897⟩,
  ⟨4992585,5201277⟩,
  ⟨4991943,5200658⟩,
  ⟨4991302,5200040⟩,
  ⟨4990662,5199423⟩,
  ⟨4990023,5198807⟩,
  ⟨4989385,5198192⟩,
  ⟨4988747,5197578⟩,
  ⟨4988111,5196964⟩
]

theorem screenB599700Block00576_00608 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00576 screenB599700Boundary00608 screenB599700Rows00576_00608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 576 screenB599700Rows00576_00608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows00608_00640 : List CellEndpoint := [
  ⟨4987476,5196352⟩,
  ⟨4986842,5195741⟩,
  ⟨4986209,5195130⟩,
  ⟨4985576,5194521⟩,
  ⟨4984945,5193912⟩,
  ⟨4984315,5193305⟩,
  ⟨4983685,5192698⟩,
  ⟨4983057,5192092⟩,
  ⟨4982429,5191487⟩,
  ⟨4981803,5190883⟩,
  ⟨4981177,5190280⟩,
  ⟨4980553,5189678⟩,
  ⟨4979929,5189077⟩,
  ⟨4979306,5188477⟩,
  ⟨4978684,5187877⟩,
  ⟨4978063,5187279⟩,
  ⟨4977443,5186681⟩,
  ⟨4976824,5186085⟩,
  ⟨4976206,5185489⟩,
  ⟨4975588,5184894⟩,
  ⟨4974972,5184300⟩,
  ⟨4974356,5183707⟩,
  ⟨4973742,5183114⟩,
  ⟨4973128,5182523⟩,
  ⟨4972515,5181932⟩,
  ⟨4971904,5181343⟩,
  ⟨4971293,5180754⟩,
  ⟨4970682,5180166⟩,
  ⟨4970073,5179579⟩,
  ⟨4969465,5178993⟩,
  ⟨4968858,5178407⟩,
  ⟨4968251,5177823⟩
]

theorem screenB599700Block00608_00640 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00608 screenB599700Boundary00640 screenB599700Rows00608_00640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 608 screenB599700Rows00608_00640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows00640_00672 : List CellEndpoint := [
  ⟨4967645,5177239⟩,
  ⟨4967041,5176656⟩,
  ⟨4966437,5176074⟩,
  ⟨4965834,5175493⟩,
  ⟨4965231,5174913⟩,
  ⟨4964630,5174333⟩,
  ⟨4964030,5173755⟩,
  ⟨4963430,5173177⟩,
  ⟨4962831,5172600⟩,
  ⟨4962233,5172024⟩,
  ⟨4961636,5171449⟩,
  ⟨4961040,5170874⟩,
  ⟨4960445,5170301⟩,
  ⟨4959850,5169728⟩,
  ⟨4959257,5169156⟩,
  ⟨4958664,5168585⟩,
  ⟨4958072,5168014⟩,
  ⟨4957481,5167445⟩,
  ⟨4956890,5166876⟩,
  ⟨4956301,5166308⟩,
  ⟨4955712,5165741⟩,
  ⟨4955124,5165175⟩,
  ⟨4954537,5164609⟩,
  ⟨4953951,5164044⟩,
  ⟨4953366,5163481⟩,
  ⟨4952781,5162917⟩,
  ⟨4952198,5162355⟩,
  ⟨4951615,5161793⟩,
  ⟨4951032,5161233⟩,
  ⟨4950451,5160673⟩,
  ⟨4949871,5160113⟩,
  ⟨4949291,5159555⟩
]

theorem screenB599700Block00640_00672 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00640 screenB599700Boundary00672 screenB599700Rows00640_00672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 640 screenB599700Rows00640_00672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows00672_00704 : List CellEndpoint := [
  ⟨4948712,5158997⟩,
  ⟨4948134,5158440⟩,
  ⟨4947557,5157884⟩,
  ⟨4946980,5157329⟩,
  ⟨4946404,5156774⟩,
  ⟨4945829,5156220⟩,
  ⟨4945255,5155667⟩,
  ⟨4944682,5155115⟩,
  ⟨4944109,5154563⟩,
  ⟨4943537,5154013⟩,
  ⟨4942966,5153463⟩,
  ⟨4942396,5152913⟩,
  ⟨4941827,5152365⟩,
  ⟨4941258,5151817⟩,
  ⟨4940690,5151270⟩,
  ⟨4940123,5150724⟩,
  ⟨4939556,5150178⟩,
  ⟨4938991,5149633⟩,
  ⟨4938426,5149089⟩,
  ⟨4937862,5148546⟩,
  ⟨4937298,5148003⟩,
  ⟨4936735,5147461⟩,
  ⟨4936174,5146920⟩,
  ⟨4935612,5146380⟩,
  ⟨4935052,5145840⟩,
  ⟨4934492,5145301⟩,
  ⟨4933933,5144763⟩,
  ⟨4933375,5144225⟩,
  ⟨4932818,5143688⟩,
  ⟨4932261,5143152⟩,
  ⟨4931705,5142617⟩,
  ⟨4931150,5142082⟩
]

theorem screenB599700Block00672_00704 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00672 screenB599700Boundary00704 screenB599700Rows00672_00704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 672 screenB599700Rows00672_00704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows00704_00736 : List CellEndpoint := [
  ⟨4930595,5141548⟩,
  ⟨4930042,5141015⟩,
  ⟨4929489,5140482⟩,
  ⟨4928936,5139950⟩,
  ⟨4928385,5139419⟩,
  ⟨4927834,5138888⟩,
  ⟨4927284,5138359⟩,
  ⟨4926734,5137829⟩,
  ⟨4926185,5137301⟩,
  ⟨4925637,5136773⟩,
  ⟨4925090,5136246⟩,
  ⟨4924543,5135720⟩,
  ⟨4923998,5135194⟩,
  ⟨4923452,5134669⟩,
  ⟨4922908,5134145⟩,
  ⟨4922364,5133621⟩,
  ⟨4921821,5133099⟩,
  ⟨4921279,5132576⟩,
  ⟨4920737,5132055⟩,
  ⟨4920196,5131534⟩,
  ⟨4919656,5131014⟩,
  ⟨4919116,5130494⟩,
  ⟨4918577,5129975⟩,
  ⟨4918039,5129457⟩,
  ⟨4917501,5128939⟩,
  ⟨4916964,5128422⟩,
  ⟨4916428,5127906⟩,
  ⟨4915893,5127390⟩,
  ⟨4915358,5126876⟩,
  ⟨4914823,5126361⟩,
  ⟨4914290,5125848⟩,
  ⟨4913757,5125335⟩
]

theorem screenB599700Block00704_00736 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00704 screenB599700Boundary00736 screenB599700Rows00704_00736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 704 screenB599700Rows00704_00736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows00736_00768 : List CellEndpoint := [
  ⟨4913225,5124822⟩,
  ⟨4912693,5124311⟩,
  ⟨4912163,5123800⟩,
  ⟨4911633,5123289⟩,
  ⟨4911103,5122779⟩,
  ⟨4910574,5122270⟩,
  ⟨4910046,5121762⟩,
  ⟨4909518,5121254⟩,
  ⟨4908992,5120747⟩,
  ⟨4908465,5120240⟩,
  ⟨4907940,5119734⟩,
  ⟨4907415,5119229⟩,
  ⟨4906891,5118724⟩,
  ⟨4906367,5118220⟩,
  ⟨4905844,5117717⟩,
  ⟨4905322,5117214⟩,
  ⟨4904800,5116712⟩,
  ⟨4904279,5116210⟩,
  ⟨4903759,5115709⟩,
  ⟨4903239,5115209⟩,
  ⟨4902720,5114709⟩,
  ⟨4902201,5114210⟩,
  ⟨4901683,5113712⟩,
  ⟨4901166,5113214⟩,
  ⟨4900650,5112717⟩,
  ⟨4900134,5112220⟩,
  ⟨4899618,5111724⟩,
  ⟨4899104,5111229⟩,
  ⟨4898589,5110734⟩,
  ⟨4898076,5110240⟩,
  ⟨4897563,5109746⟩,
  ⟨4897051,5109253⟩
]

theorem screenB599700Block00736_00768 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00736 screenB599700Boundary00768 screenB599700Rows00736_00768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 736 screenB599700Rows00736_00768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows00768_00800 : List CellEndpoint := [
  ⟨4896539,5108761⟩,
  ⟨4896028,5108269⟩,
  ⟨4895518,5107778⟩,
  ⟨4895008,5107287⟩,
  ⟨4894499,5106797⟩,
  ⟨4893990,5106308⟩,
  ⟨4893482,5105819⟩,
  ⟨4892975,5105330⟩,
  ⟨4892468,5104843⟩,
  ⟨4891962,5104356⟩,
  ⟨4891457,5103869⟩,
  ⟨4890952,5103383⟩,
  ⟨4890447,5102898⟩,
  ⟨4889944,5102413⟩,
  ⟨4889441,5101929⟩,
  ⟨4888938,5101445⟩,
  ⟨4888436,5100962⟩,
  ⟨4887935,5100480⟩,
  ⟨4887434,5099998⟩,
  ⟨4886934,5099516⟩,
  ⟨4886434,5099036⟩,
  ⟨4885935,5098555⟩,
  ⟨4885437,5098076⟩,
  ⟨4884939,5097597⟩,
  ⟨4884442,5097118⟩,
  ⟨4883945,5096640⟩,
  ⟨4883449,5096163⟩,
  ⟨4882953,5095686⟩,
  ⟨4882458,5095210⟩,
  ⟨4881964,5094734⟩,
  ⟨4881470,5094259⟩,
  ⟨4880977,5093784⟩
]

theorem screenB599700Block00768_00800 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00768 screenB599700Boundary00800 screenB599700Rows00768_00800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 768 screenB599700Rows00768_00800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows00800_00832 : List CellEndpoint := [
  ⟨4880484,5093310⟩,
  ⟨4879992,5092837⟩,
  ⟨4879500,5092364⟩,
  ⟨4879009,5091892⟩,
  ⟨4878519,5091420⟩,
  ⟨4878029,5090948⟩,
  ⟨4877540,5090478⟩,
  ⟨4877051,5090007⟩,
  ⟨4876563,5089538⟩,
  ⟨4876075,5089069⟩,
  ⟨4875588,5088600⟩,
  ⟨4875102,5088132⟩,
  ⟨4874616,5087664⟩,
  ⟨4874131,5087197⟩,
  ⟨4873646,5086731⟩,
  ⟨4873162,5086265⟩,
  ⟨4872678,5085800⟩,
  ⟨4872195,5085335⟩,
  ⟨4871712,5084870⟩,
  ⟨4871230,5084407⟩,
  ⟨4870748,5083943⟩,
  ⟨4870267,5083481⟩,
  ⟨4869787,5083018⟩,
  ⟨4869307,5082557⟩,
  ⟨4868827,5082096⟩,
  ⟨4868349,5081635⟩,
  ⟨4867870,5081175⟩,
  ⟨4867393,5080715⟩,
  ⟨4866915,5080256⟩,
  ⟨4866439,5079797⟩,
  ⟨4865962,5079339⟩,
  ⟨4865487,5078882⟩
]

theorem screenB599700Block00800_00832 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00800 screenB599700Boundary00832 screenB599700Rows00800_00832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 800 screenB599700Rows00800_00832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows00832_00864 : List CellEndpoint := [
  ⟨4865012,5078425⟩,
  ⟨4864537,5077968⟩,
  ⟨4864063,5077512⟩,
  ⟨4863589,5077057⟩,
  ⟨4863116,5076602⟩,
  ⟨4862644,5076147⟩,
  ⟨4862172,5075693⟩,
  ⟨4861700,5075240⟩,
  ⟨4861229,5074787⟩,
  ⟨4860759,5074334⟩,
  ⟨4860289,5073882⟩,
  ⟨4859820,5073431⟩,
  ⟨4859351,5072980⟩,
  ⟨4858882,5072529⟩,
  ⟨4858414,5072079⟩,
  ⟨4857947,5071630⟩,
  ⟨4857480,5071181⟩,
  ⟨4857014,5070732⟩,
  ⟨4856548,5070284⟩,
  ⟨4856083,5069836⟩,
  ⟨4855618,5069389⟩,
  ⟨4855154,5068943⟩,
  ⟨4854690,5068497⟩,
  ⟨4854226,5068051⟩,
  ⟨4853764,5067606⟩,
  ⟨4853301,5067161⟩,
  ⟨4852840,5066717⟩,
  ⟨4852378,5066274⟩,
  ⟨4851917,5065830⟩,
  ⟨4851457,5065388⟩,
  ⟨4850997,5064945⟩,
  ⟨4850538,5064504⟩
]

theorem screenB599700Block00832_00864 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00832 screenB599700Boundary00864 screenB599700Rows00832_00864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 832 screenB599700Rows00832_00864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows00864_00896 : List CellEndpoint := [
  ⟨4850079,5064062⟩,
  ⟨4849621,5063622⟩,
  ⟨4849163,5063181⟩,
  ⟨4848705,5062741⟩,
  ⟨4848248,5062302⟩,
  ⟨4847792,5061863⟩,
  ⟨4847336,5061425⟩,
  ⟨4846881,5060987⟩,
  ⟨4846426,5060549⟩,
  ⟨4845971,5060112⟩,
  ⟨4845517,5059675⟩,
  ⟨4845064,5059239⟩,
  ⟨4844611,5058804⟩,
  ⟨4844158,5058368⟩,
  ⟨4843706,5057934⟩,
  ⟨4843254,5057499⟩,
  ⟨4842803,5057066⟩,
  ⟨4842353,5056632⟩,
  ⟨4841902,5056199⟩,
  ⟨4841453,5055767⟩,
  ⟨4841003,5055335⟩,
  ⟨4840555,5054903⟩,
  ⟨4840106,5054472⟩,
  ⟨4839658,5054042⟩,
  ⟨4839211,5053612⟩,
  ⟨4838764,5053182⟩,
  ⟨4838318,5052753⟩,
  ⟨4837872,5052324⟩,
  ⟨4837426,5051895⟩,
  ⟨4836981,5051467⟩,
  ⟨4836536,5051040⟩,
  ⟨4836092,5050613⟩
]

theorem screenB599700Block00864_00896 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00864 screenB599700Boundary00896 screenB599700Rows00864_00896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 864 screenB599700Rows00864_00896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows00896_00928 : List CellEndpoint := [
  ⟨4835648,5050186⟩,
  ⟨4835205,5049760⟩,
  ⟨4834762,5049334⟩,
  ⟨4834320,5048909⟩,
  ⟨4833878,5048484⟩,
  ⟨4833437,5048060⟩,
  ⟨4832996,5047636⟩,
  ⟨4832555,5047212⟩,
  ⟨4832115,5046789⟩,
  ⟨4831676,5046367⟩,
  ⟨4831236,5045944⟩,
  ⟨4830798,5045523⟩,
  ⟨4830359,5045101⟩,
  ⟨4829921,5044680⟩,
  ⟨4829484,5044260⟩,
  ⟨4829047,5043840⟩,
  ⟨4828611,5043420⟩,
  ⟨4828175,5043001⟩,
  ⟨4827739,5042582⟩,
  ⟨4827304,5042164⟩,
  ⟨4826869,5041746⟩,
  ⟨4826435,5041328⟩,
  ⟨4826001,5040911⟩,
  ⟨4825567,5040495⟩,
  ⟨4825134,5040078⟩,
  ⟨4824702,5039662⟩,
  ⟨4824270,5039247⟩,
  ⟨4823838,5038832⟩,
  ⟨4823407,5038417⟩,
  ⟨4822976,5038003⟩,
  ⟨4822545,5037590⟩,
  ⟨4822115,5037176⟩
]

theorem screenB599700Block00896_00928 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00896 screenB599700Boundary00928 screenB599700Rows00896_00928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 896 screenB599700Rows00896_00928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows00928_00960 : List CellEndpoint := [
  ⟨4821686,5036763⟩,
  ⟨4821257,5036351⟩,
  ⟨4820828,5035939⟩,
  ⟨4820400,5035527⟩,
  ⟨4819972,5035116⟩,
  ⟨4819544,5034705⟩,
  ⟨4819117,5034295⟩,
  ⟨4818691,5033884⟩,
  ⟨4818265,5033475⟩,
  ⟨4817839,5033066⟩,
  ⟨4817413,5032657⟩,
  ⟨4816989,5032248⟩,
  ⟨4816564,5031840⟩,
  ⟨4816140,5031433⟩,
  ⟨4815716,5031026⟩,
  ⟨4815293,5030619⟩,
  ⟨4814870,5030212⟩,
  ⟨4814448,5029806⟩,
  ⟨4814026,5029401⟩,
  ⟨4813604,5028996⟩,
  ⟨4813183,5028591⟩,
  ⟨4812762,5028186⟩,
  ⟨4812342,5027782⟩,
  ⟨4811922,5027379⟩,
  ⟨4811502,5026975⟩,
  ⟨4811083,5026573⟩,
  ⟨4810664,5026170⟩,
  ⟨4810246,5025768⟩,
  ⟨4809828,5025366⟩,
  ⟨4809410,5024965⟩,
  ⟨4808993,5024564⟩,
  ⟨4808577,5024164⟩
]

theorem screenB599700Block00928_00960 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00928 screenB599700Boundary00960 screenB599700Rows00928_00960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 928 screenB599700Rows00928_00960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows00960_00992 : List CellEndpoint := [
  ⟨4808160,5023764⟩,
  ⟨4807744,5023364⟩,
  ⟨4807329,5022965⟩,
  ⟨4806914,5022566⟩,
  ⟨4806499,5022167⟩,
  ⟨4806085,5021769⟩,
  ⟨4805671,5021371⟩,
  ⟨4805257,5020974⟩,
  ⟨4804844,5020577⟩,
  ⟨4804431,5020180⟩,
  ⟨4804019,5019784⟩,
  ⟨4803607,5019388⟩,
  ⟨4803195,5018992⟩,
  ⟨4802784,5018597⟩,
  ⟨4802373,5018203⟩,
  ⟨4801963,5017808⟩,
  ⟨4801553,5017414⟩,
  ⟨4801143,5017021⟩,
  ⟨4800734,5016627⟩,
  ⟨4800325,5016234⟩,
  ⟨4799916,5015842⟩,
  ⟨4799508,5015450⟩,
  ⟨4799101,5015058⟩,
  ⟨4798693,5014667⟩,
  ⟨4798286,5014276⟩,
  ⟨4797880,5013885⟩,
  ⟨4797473,5013495⟩,
  ⟨4797068,5013105⟩,
  ⟨4796662,5012715⟩,
  ⟨4796257,5012326⟩,
  ⟨4795852,5011937⟩,
  ⟨4795448,5011549⟩
]

theorem screenB599700Block00960_00992 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00960 screenB599700Boundary00992 screenB599700Rows00960_00992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 960 screenB599700Rows00960_00992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows00992_01024 : List CellEndpoint := [
  ⟨4795044,5011160⟩,
  ⟨4794641,5010773⟩,
  ⟨4794237,5010385⟩,
  ⟨4793835,5009998⟩,
  ⟨4793432,5009612⟩,
  ⟨4793030,5009225⟩,
  ⟨4792628,5008839⟩,
  ⟨4792227,5008454⟩,
  ⟨4791826,5008069⟩,
  ⟨4791426,5007684⟩,
  ⟨4791025,5007299⟩,
  ⟨4790625,5006915⟩,
  ⟨4790226,5006531⟩,
  ⟨4789827,5006148⟩,
  ⟨4789428,5005765⟩,
  ⟨4789030,5005382⟩,
  ⟨4788632,5005000⟩,
  ⟨4788234,5004618⟩,
  ⟨4787837,5004236⟩,
  ⟨4787440,5003855⟩,
  ⟨4787043,5003474⟩,
  ⟨4786647,5003093⟩,
  ⟨4786251,5002713⟩,
  ⟨4785856,5002333⟩,
  ⟨4785461,5001953⟩,
  ⟨4785066,5001574⟩,
  ⟨4784671,5001195⟩,
  ⟨4784277,5000817⟩,
  ⟨4783884,5000439⟩,
  ⟨4783490,5000061⟩,
  ⟨4783097,4999683⟩,
  ⟨4782705,4999306⟩
]

theorem screenB599700Block00992_01024 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00992 screenB599700Boundary01024 screenB599700Rows00992_01024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 992 screenB599700Rows00992_01024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows00000_00064 : List CellEndpoint := screenB599700Rows00000_00032++screenB599700Rows00032_00064
theorem screenB599700Block00000_00064 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00000 screenB599700Boundary00064 screenB599700Rows00000_00064 :=
  screenB599700Block00000_00032.append screenB599700Block00032_00064

def screenB599700Rows00064_00128 : List CellEndpoint := screenB599700Rows00064_00096++screenB599700Rows00096_00128
theorem screenB599700Block00064_00128 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00064 screenB599700Boundary00128 screenB599700Rows00064_00128 :=
  screenB599700Block00064_00096.append screenB599700Block00096_00128

def screenB599700Rows00000_00128 : List CellEndpoint := screenB599700Rows00000_00064++screenB599700Rows00064_00128
theorem screenB599700Block00000_00128 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00000 screenB599700Boundary00128 screenB599700Rows00000_00128 :=
  screenB599700Block00000_00064.append screenB599700Block00064_00128

def screenB599700Rows00128_00192 : List CellEndpoint := screenB599700Rows00128_00160++screenB599700Rows00160_00192
theorem screenB599700Block00128_00192 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00128 screenB599700Boundary00192 screenB599700Rows00128_00192 :=
  screenB599700Block00128_00160.append screenB599700Block00160_00192

def screenB599700Rows00192_00256 : List CellEndpoint := screenB599700Rows00192_00224++screenB599700Rows00224_00256
theorem screenB599700Block00192_00256 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00192 screenB599700Boundary00256 screenB599700Rows00192_00256 :=
  screenB599700Block00192_00224.append screenB599700Block00224_00256

def screenB599700Rows00128_00256 : List CellEndpoint := screenB599700Rows00128_00192++screenB599700Rows00192_00256
theorem screenB599700Block00128_00256 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00128 screenB599700Boundary00256 screenB599700Rows00128_00256 :=
  screenB599700Block00128_00192.append screenB599700Block00192_00256

def screenB599700Rows00000_00256 : List CellEndpoint := screenB599700Rows00000_00128++screenB599700Rows00128_00256
theorem screenB599700Block00000_00256 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00000 screenB599700Boundary00256 screenB599700Rows00000_00256 :=
  screenB599700Block00000_00128.append screenB599700Block00128_00256

def screenB599700Rows00256_00320 : List CellEndpoint := screenB599700Rows00256_00288++screenB599700Rows00288_00320
theorem screenB599700Block00256_00320 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00256 screenB599700Boundary00320 screenB599700Rows00256_00320 :=
  screenB599700Block00256_00288.append screenB599700Block00288_00320

def screenB599700Rows00320_00384 : List CellEndpoint := screenB599700Rows00320_00352++screenB599700Rows00352_00384
theorem screenB599700Block00320_00384 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00320 screenB599700Boundary00384 screenB599700Rows00320_00384 :=
  screenB599700Block00320_00352.append screenB599700Block00352_00384

def screenB599700Rows00256_00384 : List CellEndpoint := screenB599700Rows00256_00320++screenB599700Rows00320_00384
theorem screenB599700Block00256_00384 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00256 screenB599700Boundary00384 screenB599700Rows00256_00384 :=
  screenB599700Block00256_00320.append screenB599700Block00320_00384

def screenB599700Rows00384_00448 : List CellEndpoint := screenB599700Rows00384_00416++screenB599700Rows00416_00448
theorem screenB599700Block00384_00448 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00384 screenB599700Boundary00448 screenB599700Rows00384_00448 :=
  screenB599700Block00384_00416.append screenB599700Block00416_00448

def screenB599700Rows00448_00512 : List CellEndpoint := screenB599700Rows00448_00480++screenB599700Rows00480_00512
theorem screenB599700Block00448_00512 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00448 screenB599700Boundary00512 screenB599700Rows00448_00512 :=
  screenB599700Block00448_00480.append screenB599700Block00480_00512

def screenB599700Rows00384_00512 : List CellEndpoint := screenB599700Rows00384_00448++screenB599700Rows00448_00512
theorem screenB599700Block00384_00512 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00384 screenB599700Boundary00512 screenB599700Rows00384_00512 :=
  screenB599700Block00384_00448.append screenB599700Block00448_00512

def screenB599700Rows00256_00512 : List CellEndpoint := screenB599700Rows00256_00384++screenB599700Rows00384_00512
theorem screenB599700Block00256_00512 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00256 screenB599700Boundary00512 screenB599700Rows00256_00512 :=
  screenB599700Block00256_00384.append screenB599700Block00384_00512

def screenB599700Rows00000_00512 : List CellEndpoint := screenB599700Rows00000_00256++screenB599700Rows00256_00512
theorem screenB599700Block00000_00512 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00000 screenB599700Boundary00512 screenB599700Rows00000_00512 :=
  screenB599700Block00000_00256.append screenB599700Block00256_00512

def screenB599700Rows00512_00576 : List CellEndpoint := screenB599700Rows00512_00544++screenB599700Rows00544_00576
theorem screenB599700Block00512_00576 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00512 screenB599700Boundary00576 screenB599700Rows00512_00576 :=
  screenB599700Block00512_00544.append screenB599700Block00544_00576

def screenB599700Rows00576_00640 : List CellEndpoint := screenB599700Rows00576_00608++screenB599700Rows00608_00640
theorem screenB599700Block00576_00640 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00576 screenB599700Boundary00640 screenB599700Rows00576_00640 :=
  screenB599700Block00576_00608.append screenB599700Block00608_00640

def screenB599700Rows00512_00640 : List CellEndpoint := screenB599700Rows00512_00576++screenB599700Rows00576_00640
theorem screenB599700Block00512_00640 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00512 screenB599700Boundary00640 screenB599700Rows00512_00640 :=
  screenB599700Block00512_00576.append screenB599700Block00576_00640

def screenB599700Rows00640_00704 : List CellEndpoint := screenB599700Rows00640_00672++screenB599700Rows00672_00704
theorem screenB599700Block00640_00704 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00640 screenB599700Boundary00704 screenB599700Rows00640_00704 :=
  screenB599700Block00640_00672.append screenB599700Block00672_00704

def screenB599700Rows00704_00768 : List CellEndpoint := screenB599700Rows00704_00736++screenB599700Rows00736_00768
theorem screenB599700Block00704_00768 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00704 screenB599700Boundary00768 screenB599700Rows00704_00768 :=
  screenB599700Block00704_00736.append screenB599700Block00736_00768

def screenB599700Rows00640_00768 : List CellEndpoint := screenB599700Rows00640_00704++screenB599700Rows00704_00768
theorem screenB599700Block00640_00768 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00640 screenB599700Boundary00768 screenB599700Rows00640_00768 :=
  screenB599700Block00640_00704.append screenB599700Block00704_00768

def screenB599700Rows00512_00768 : List CellEndpoint := screenB599700Rows00512_00640++screenB599700Rows00640_00768
theorem screenB599700Block00512_00768 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00512 screenB599700Boundary00768 screenB599700Rows00512_00768 :=
  screenB599700Block00512_00640.append screenB599700Block00640_00768

def screenB599700Rows00768_00832 : List CellEndpoint := screenB599700Rows00768_00800++screenB599700Rows00800_00832
theorem screenB599700Block00768_00832 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00768 screenB599700Boundary00832 screenB599700Rows00768_00832 :=
  screenB599700Block00768_00800.append screenB599700Block00800_00832

def screenB599700Rows00832_00896 : List CellEndpoint := screenB599700Rows00832_00864++screenB599700Rows00864_00896
theorem screenB599700Block00832_00896 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00832 screenB599700Boundary00896 screenB599700Rows00832_00896 :=
  screenB599700Block00832_00864.append screenB599700Block00864_00896

def screenB599700Rows00768_00896 : List CellEndpoint := screenB599700Rows00768_00832++screenB599700Rows00832_00896
theorem screenB599700Block00768_00896 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00768 screenB599700Boundary00896 screenB599700Rows00768_00896 :=
  screenB599700Block00768_00832.append screenB599700Block00832_00896

def screenB599700Rows00896_00960 : List CellEndpoint := screenB599700Rows00896_00928++screenB599700Rows00928_00960
theorem screenB599700Block00896_00960 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00896 screenB599700Boundary00960 screenB599700Rows00896_00960 :=
  screenB599700Block00896_00928.append screenB599700Block00928_00960

def screenB599700Rows00960_01024 : List CellEndpoint := screenB599700Rows00960_00992++screenB599700Rows00992_01024
theorem screenB599700Block00960_01024 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00960 screenB599700Boundary01024 screenB599700Rows00960_01024 :=
  screenB599700Block00960_00992.append screenB599700Block00992_01024

def screenB599700Rows00896_01024 : List CellEndpoint := screenB599700Rows00896_00960++screenB599700Rows00960_01024
theorem screenB599700Block00896_01024 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00896 screenB599700Boundary01024 screenB599700Rows00896_01024 :=
  screenB599700Block00896_00960.append screenB599700Block00960_01024

def screenB599700Rows00768_01024 : List CellEndpoint := screenB599700Rows00768_00896++screenB599700Rows00896_01024
theorem screenB599700Block00768_01024 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00768 screenB599700Boundary01024 screenB599700Rows00768_01024 :=
  screenB599700Block00768_00896.append screenB599700Block00896_01024

def screenB599700Rows00512_01024 : List CellEndpoint := screenB599700Rows00512_00768++screenB599700Rows00768_01024
theorem screenB599700Block00512_01024 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00512 screenB599700Boundary01024 screenB599700Rows00512_01024 :=
  screenB599700Block00512_00768.append screenB599700Block00768_01024

def screenB599700Rows00000_01024 : List CellEndpoint := screenB599700Rows00000_00512++screenB599700Rows00512_01024
theorem screenB599700Block00000_01024 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00000 screenB599700Boundary01024 screenB599700Rows00000_01024 :=
  screenB599700Block00000_00512.append screenB599700Block00512_01024

end V8.RealModel.ScreenGrid
