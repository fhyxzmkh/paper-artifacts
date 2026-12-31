import V8Math.ScreenB546400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB546400Rows00000_00032 : List CellEndpoint := [
  ⟨7048254,8000000⟩,
  ⟨6852697,7199598⟩,
  ⟨6735775,7008108⟩,
  ⟨6651621,6893721⟩,
  ⟨6585636,6811443⟩,
  ⟨6531249,6746959⟩,
  ⟨6484924,6693829⟩,
  ⟨6444538,6648590⟩,
  ⟨6408713,6609163⟩,
  ⟨6376504,6574197⟩,
  ⟨6347232,6542768⟩,
  ⟨6320396,6514211⟩,
  ⟨6295613,6488036⟩,
  ⟨6272584,6463868⟩,
  ⟨6251071,6441414⟩,
  ⟨6230884,6420442⟩,
  ⟨6211863,6400765⟩,
  ⟨6193879,6382229⟩,
  ⟨6176822,6364705⟩,
  ⟨6160598,6348086⟩,
  ⟨6145129,6332281⟩,
  ⟨6130344,6317213⟩,
  ⟨6116185,6302814⟩,
  ⟨6102599,6289025⟩,
  ⟨6089540,6275796⟩,
  ⟨6076969,6263082⟩,
  ⟨6064849,6250844⟩,
  ⟨6053148,6239046⟩,
  ⟨6041837,6227657⟩,
  ⟨6030890,6216649⟩,
  ⟨6020285,6205996⟩,
  ⟨6009999,6195676⟩
]

theorem screenB546400Block00000_00032 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00000 screenB546400Boundary00032 screenB546400Rows00000_00032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 0 screenB546400Rows00000_00032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows00032_00064 : List CellEndpoint := [
  ⟨6000014,6185668⟩,
  ⟨5990311,6175953⟩,
  ⟨5980876,6166515⟩,
  ⟨5971693,6157337⟩,
  ⟨5962748,6148404⟩,
  ⟨5954030,6139705⟩,
  ⟨5945527,6131227⟩,
  ⟨5937228,6122958⟩,
  ⟨5929123,6114888⟩,
  ⟨5921203,6107007⟩,
  ⟨5913460,6099307⟩,
  ⟨5905886,6091780⟩,
  ⟨5898473,6084417⟩,
  ⟨5891214,6077211⟩,
  ⟨5884103,6070155⟩,
  ⟨5877134,6063244⟩,
  ⟨5870301,6056471⟩,
  ⟨5863599,6049831⟩,
  ⟨5857022,6043318⟩,
  ⟨5850567,6036928⟩,
  ⟨5844228,6030655⟩,
  ⟨5838001,6024496⟩,
  ⟨5831882,6018446⟩,
  ⟨5825867,6012502⟩,
  ⟨5819953,6006659⟩,
  ⟨5814136,6000915⟩,
  ⟨5808414,5995265⟩,
  ⟨5802782,5989707⟩,
  ⟨5797239,5984237⟩,
  ⟨5791780,5978854⟩,
  ⟨5786405,5973553⟩,
  ⟨5781109,5968333⟩
]

theorem screenB546400Block00032_00064 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00032 screenB546400Boundary00064 screenB546400Rows00032_00064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 32 screenB546400Rows00032_00064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows00064_00096 : List CellEndpoint := [
  ⟨5775891,5963190⟩,
  ⟨5770748,5958124⟩,
  ⟨5765678,5953130⟩,
  ⟨5760680,5948208⟩,
  ⟨5755750,5943355⟩,
  ⟨5750887,5938569⟩,
  ⟨5746090,5933849⟩,
  ⟨5741355,5929192⟩,
  ⟨5736683,5924597⟩,
  ⟨5732070,5920061⟩,
  ⟨5727516,5915584⟩,
  ⟨5723019,5911165⟩,
  ⟨5718578,5906800⟩,
  ⟨5714190,5902490⟩,
  ⟨5709856,5898232⟩,
  ⟨5705572,5894026⟩,
  ⟨5701339,5889870⟩,
  ⟨5697155,5885763⟩,
  ⟨5693019,5881703⟩,
  ⟨5688930,5877690⟩,
  ⟨5684886,5873723⟩,
  ⟨5680887,5869800⟩,
  ⟨5676932,5865920⟩,
  ⟨5673019,5862083⟩,
  ⟨5669148,5858287⟩,
  ⟨5665317,5854532⟩,
  ⟨5661527,5850817⟩,
  ⟨5657776,5847141⟩,
  ⟨5654062,5843502⟩,
  ⟨5650387,5839901⟩,
  ⟨5646748,5836336⟩,
  ⟨5643145,5832807⟩
]

theorem screenB546400Block00064_00096 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00064 screenB546400Boundary00096 screenB546400Rows00064_00096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 64 screenB546400Rows00064_00096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows00096_00128 : List CellEndpoint := [
  ⟨5639577,5829313⟩,
  ⟨5636043,5825853⟩,
  ⟨5632544,5822427⟩,
  ⟨5629077,5819034⟩,
  ⟨5625643,5815672⟩,
  ⟨5622241,5812343⟩,
  ⟨5618871,5809044⟩,
  ⟨5615530,5805776⟩,
  ⟨5612220,5802538⟩,
  ⟨5608940,5799329⟩,
  ⟨5605689,5796149⟩,
  ⟨5602466,5792997⟩,
  ⟨5599271,5789873⟩,
  ⟨5596103,5786776⟩,
  ⟨5592963,5783706⟩,
  ⟨5589849,5780662⟩,
  ⟨5586761,5777644⟩,
  ⟨5583699,5774651⟩,
  ⟨5580662,5771683⟩,
  ⟨5577649,5768740⟩,
  ⟨5574661,5765820⟩,
  ⟨5571697,5762925⟩,
  ⟨5568757,5760052⟩,
  ⟨5565839,5757203⟩,
  ⟨5562945,5754376⟩,
  ⟨5560073,5751571⟩,
  ⟨5557222,5748788⟩,
  ⟨5554394,5746026⟩,
  ⟨5551587,5743286⟩,
  ⟨5548801,5740566⟩,
  ⟨5546036,5737867⟩,
  ⟨5543291,5735188⟩
]

theorem screenB546400Block00096_00128 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00096 screenB546400Boundary00128 screenB546400Rows00096_00128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 96 screenB546400Rows00096_00128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows00128_00160 : List CellEndpoint := [
  ⟨5540566,5732529⟩,
  ⟨5537861,5729890⟩,
  ⟨5535176,5727269⟩,
  ⟨5532510,5724668⟩,
  ⟨5529862,5722085⟩,
  ⟨5527234,5719521⟩,
  ⟨5524623,5716974⟩,
  ⟨5522031,5714446⟩,
  ⟨5519457,5711935⟩,
  ⟨5516900,5709442⟩,
  ⟨5514361,5706966⟩,
  ⟨5511838,5704506⟩,
  ⟨5509333,5702064⟩,
  ⟨5506844,5699637⟩,
  ⟨5504372,5697227⟩,
  ⟨5501916,5694833⟩,
  ⟨5499475,5692454⟩,
  ⟨5497051,5690091⟩,
  ⟨5494642,5687744⟩,
  ⟨5492249,5685411⟩,
  ⟨5489870,5683094⟩,
  ⟨5487507,5680791⟩,
  ⟨5485158,5678503⟩,
  ⟨5482824,5676229⟩,
  ⟨5480504,5673969⟩,
  ⟨5478199,5671723⟩,
  ⟨5475907,5669491⟩,
  ⟨5473630,5667272⟩,
  ⟨5471366,5665067⟩,
  ⟨5469115,5662876⟩,
  ⟨5466878,5660697⟩,
  ⟨5464654,5658532⟩
]

theorem screenB546400Block00128_00160 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00128 screenB546400Boundary00160 screenB546400Rows00128_00160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 128 screenB546400Rows00128_00160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows00160_00192 : List CellEndpoint := [
  ⟨5462443,5656379⟩,
  ⟨5460245,5654239⟩,
  ⟨5458059,5652111⟩,
  ⟨5455886,5649996⟩,
  ⟨5453726,5647892⟩,
  ⟨5451578,5645801⟩,
  ⟨5449442,5643722⟩,
  ⟨5447317,5641655⟩,
  ⟨5445205,5639599⟩,
  ⟨5443105,5637555⟩,
  ⟨5441016,5635522⟩,
  ⟨5438938,5633500⟩,
  ⟨5436872,5631490⟩,
  ⟨5434816,5629490⟩,
  ⟨5432772,5627501⟩,
  ⟨5430739,5625523⟩,
  ⟨5428717,5623556⟩,
  ⟨5426705,5621599⟩,
  ⟨5424704,5619653⟩,
  ⟨5422713,5617716⟩,
  ⟨5420733,5615790⟩,
  ⟨5418763,5613874⟩,
  ⟨5416803,5611968⟩,
  ⟨5414853,5610072⟩,
  ⟨5412913,5608186⟩,
  ⟨5410983,5606309⟩,
  ⟨5409063,5604442⟩,
  ⟨5407152,5602584⟩,
  ⟨5405250,5600735⟩,
  ⟨5403358,5598896⟩,
  ⟨5401476,5597066⟩,
  ⟨5399602,5595244⟩
]

theorem screenB546400Block00160_00192 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00160 screenB546400Boundary00192 screenB546400Rows00160_00192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 160 screenB546400Rows00160_00192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows00192_00224 : List CellEndpoint := [
  ⟨5397738,5593432⟩,
  ⟨5395883,5591629⟩,
  ⟨5394037,5589834⟩,
  ⟨5392199,5588049⟩,
  ⟨5390370,5586271⟩,
  ⟨5388550,5584503⟩,
  ⟨5386739,5582742⟩,
  ⟨5384936,5580990⟩,
  ⟨5383142,5579247⟩,
  ⟨5381355,5577511⟩,
  ⟨5379578,5575784⟩,
  ⟨5377808,5574064⟩,
  ⟨5376046,5572353⟩,
  ⟨5374293,5570649⟩,
  ⟨5372547,5568954⟩,
  ⟨5370809,5567266⟩,
  ⟨5369080,5565585⟩,
  ⟨5367357,5563912⟩,
  ⟨5365643,5562247⟩,
  ⟨5363936,5560589⟩,
  ⟨5362237,5558939⟩,
  ⟨5360545,5557296⟩,
  ⟨5358860,5555660⟩,
  ⟨5357183,5554031⟩,
  ⟨5355513,5552409⟩,
  ⟨5353850,5550795⟩,
  ⟨5352195,5549187⟩,
  ⟨5350546,5547587⟩,
  ⟨5348905,5545993⟩,
  ⟨5347270,5544406⟩,
  ⟨5345642,5542826⟩,
  ⟨5344021,5541252⟩
]

theorem screenB546400Block00192_00224 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00192 screenB546400Boundary00224 screenB546400Rows00192_00224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 192 screenB546400Rows00192_00224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows00224_00256 : List CellEndpoint := [
  ⟨5342407,5539685⟩,
  ⟨5340800,5538125⟩,
  ⟨5339199,5536571⟩,
  ⟨5337605,5535023⟩,
  ⟨5336017,5533482⟩,
  ⟨5334436,5531948⟩,
  ⟨5332861,5530419⟩,
  ⟨5331293,5528897⟩,
  ⟨5329730,5527381⟩,
  ⟨5328175,5525871⟩,
  ⟨5326625,5524367⟩,
  ⟨5325081,5522870⟩,
  ⟨5323544,5521378⟩,
  ⟨5322013,5519892⟩,
  ⟨5320488,5518412⟩,
  ⟨5318968,5516938⟩,
  ⟨5317455,5515469⟩,
  ⟨5315947,5514007⟩,
  ⟨5314445,5512550⟩,
  ⟨5312949,5511099⟩,
  ⟨5311459,5509653⟩,
  ⟨5309975,5508213⟩,
  ⟨5308496,5506778⟩,
  ⟨5307022,5505349⟩,
  ⟨5305555,5503925⟩,
  ⟨5304092,5502507⟩,
  ⟨5302635,5501094⟩,
  ⟨5301184,5499686⟩,
  ⟨5299738,5498284⟩,
  ⟨5298297,5496887⟩,
  ⟨5296862,5495495⟩,
  ⟨5295432,5494108⟩
]

theorem screenB546400Block00224_00256 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00224 screenB546400Boundary00256 screenB546400Rows00224_00256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 224 screenB546400Rows00224_00256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows00256_00288 : List CellEndpoint := [
  ⟨5294007,5492726⟩,
  ⟨5292587,5491349⟩,
  ⟨5291172,5489978⟩,
  ⟨5289763,5488611⟩,
  ⟨5288358,5487249⟩,
  ⟨5286959,5485892⟩,
  ⟨5285565,5484540⟩,
  ⟨5284175,5483193⟩,
  ⟨5282791,5481851⟩,
  ⟨5281411,5480513⟩,
  ⟨5280036,5479181⟩,
  ⟨5278666,5477852⟩,
  ⟨5277301,5476529⟩,
  ⟨5275940,5475210⟩,
  ⟨5274584,5473896⟩,
  ⟨5273233,5472586⟩,
  ⟨5271886,5471281⟩,
  ⟨5270544,5469980⟩,
  ⟨5269207,5468684⟩,
  ⟨5267874,5467392⟩,
  ⟨5266546,5466105⟩,
  ⟨5265222,5464822⟩,
  ⟨5263903,5463543⟩,
  ⟨5262588,5462269⟩,
  ⟨5261277,5460999⟩,
  ⟨5259971,5459733⟩,
  ⟨5258669,5458472⟩,
  ⟨5257371,5457214⟩,
  ⟨5256078,5455961⟩,
  ⟨5254788,5454712⟩,
  ⟨5253503,5453467⟩,
  ⟨5252223,5452226⟩
]

theorem screenB546400Block00256_00288 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00256 screenB546400Boundary00288 screenB546400Rows00256_00288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 256 screenB546400Rows00256_00288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows00288_00320 : List CellEndpoint := [
  ⟨5250946,5450989⟩,
  ⟨5249674,5449756⟩,
  ⟨5248405,5448527⟩,
  ⟨5247141,5447303⟩,
  ⟨5245880,5446082⟩,
  ⟨5244624,5444865⟩,
  ⟨5243372,5443652⟩,
  ⟨5242123,5442442⟩,
  ⟨5240879,5441237⟩,
  ⟨5239638,5440035⟩,
  ⟨5238402,5438838⟩,
  ⟨5237169,5437643⟩,
  ⟨5235940,5436453⟩,
  ⟨5234715,5435267⟩,
  ⟨5233493,5434084⟩,
  ⟨5232276,5432905⟩,
  ⟨5231062,5431729⟩,
  ⟨5229852,5430557⟩,
  ⟨5228645,5429389⟩,
  ⟨5227443,5428224⟩,
  ⟨5226243,5427063⟩,
  ⟨5225048,5425905⟩,
  ⟨5223856,5424751⟩,
  ⟨5222667,5423600⟩,
  ⟨5221483,5422453⟩,
  ⟨5220301,5421309⟩,
  ⟨5219123,5420169⟩,
  ⟨5217949,5419032⟩,
  ⟨5216778,5417898⟩,
  ⟨5215611,5416768⟩,
  ⟨5214447,5415641⟩,
  ⟨5213286,5414518⟩
]

theorem screenB546400Block00288_00320 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00288 screenB546400Boundary00320 screenB546400Rows00288_00320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 288 screenB546400Rows00288_00320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows00320_00352 : List CellEndpoint := [
  ⟨5212129,5413397⟩,
  ⟨5210975,5412280⟩,
  ⟨5209825,5411167⟩,
  ⟨5208678,5410056⟩,
  ⟨5207534,5408949⟩,
  ⟨5206393,5407845⟩,
  ⟨5205256,5406744⟩,
  ⟨5204122,5405646⟩,
  ⟨5202991,5404552⟩,
  ⟨5201863,5403460⟩,
  ⟨5200739,5402372⟩,
  ⟨5199617,5401287⟩,
  ⟨5198499,5400204⟩,
  ⟨5197384,5399125⟩,
  ⟨5196272,5398049⟩,
  ⟨5195163,5396976⟩,
  ⟨5194057,5395906⟩,
  ⟨5192955,5394839⟩,
  ⟨5191855,5393775⟩,
  ⟨5190758,5392713⟩,
  ⟨5189665,5391655⟩,
  ⟨5188574,5390600⟩,
  ⟨5187486,5389547⟩,
  ⟨5186401,5388498⟩,
  ⟨5185320,5387451⟩,
  ⟨5184241,5386407⟩,
  ⟨5183165,5385366⟩,
  ⟨5182092,5384328⟩,
  ⟨5181021,5383293⟩,
  ⟨5179954,5382260⟩,
  ⟨5178890,5381230⟩,
  ⟨5177828,5380203⟩
]

theorem screenB546400Block00320_00352 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00320 screenB546400Boundary00352 screenB546400Rows00320_00352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 320 screenB546400Rows00320_00352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows00352_00384 : List CellEndpoint := [
  ⟨5176769,5379179⟩,
  ⟨5175713,5378157⟩,
  ⟨5174659,5377138⟩,
  ⟨5173609,5376122⟩,
  ⟨5172561,5375108⟩,
  ⟨5171516,5374097⟩,
  ⟨5170474,5373089⟩,
  ⟨5169434,5372083⟩,
  ⟨5168397,5371080⟩,
  ⟨5167363,5370080⟩,
  ⟨5166331,5369082⟩,
  ⟨5165302,5368087⟩,
  ⟨5164276,5367094⟩,
  ⟨5163252,5366104⟩,
  ⟨5162231,5365117⟩,
  ⟨5161212,5364132⟩,
  ⟨5160196,5363149⟩,
  ⟨5159183,5362169⟩,
  ⟨5158172,5361191⟩,
  ⟨5157164,5360216⟩,
  ⟨5156158,5359244⟩,
  ⟨5155155,5358274⟩,
  ⟨5154154,5357306⟩,
  ⟨5153156,5356341⟩,
  ⟨5152160,5355378⟩,
  ⟨5151166,5354417⟩,
  ⟨5150175,5353459⟩,
  ⟨5149187,5352503⟩,
  ⟨5148201,5351550⟩,
  ⟨5147217,5350599⟩,
  ⟨5146236,5349650⟩,
  ⟨5145257,5348704⟩
]

theorem screenB546400Block00352_00384 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00352 screenB546400Boundary00384 screenB546400Rows00352_00384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 352 screenB546400Rows00352_00384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows00384_00416 : List CellEndpoint := [
  ⟨5144280,5347760⟩,
  ⟨5143306,5346818⟩,
  ⟨5142335,5345878⟩,
  ⟨5141365,5344941⟩,
  ⟨5140398,5344006⟩,
  ⟨5139433,5343073⟩,
  ⟨5138471,5342143⟩,
  ⟨5137510,5341215⟩,
  ⟨5136552,5340289⟩,
  ⟨5135597,5339365⟩,
  ⟨5134643,5338443⟩,
  ⟨5133692,5337524⟩,
  ⟨5132743,5336607⟩,
  ⟨5131796,5335691⟩,
  ⟨5130852,5334779⟩,
  ⟨5129909,5333868⟩,
  ⟨5128969,5332959⟩,
  ⟨5128031,5332053⟩,
  ⟨5127096,5331148⟩,
  ⟨5126162,5330246⟩,
  ⟨5125231,5329346⟩,
  ⟨5124301,5328448⟩,
  ⟨5123374,5327551⟩,
  ⟨5122449,5326657⟩,
  ⟨5121526,5325766⟩,
  ⟨5120605,5324876⟩,
  ⟨5119686,5323988⟩,
  ⟨5118770,5323102⟩,
  ⟨5117855,5322218⟩,
  ⟨5116942,5321336⟩,
  ⟨5116032,5320456⟩,
  ⟨5115123,5319579⟩
]

theorem screenB546400Block00384_00416 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00384 screenB546400Boundary00416 screenB546400Rows00384_00416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 384 screenB546400Rows00384_00416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows00416_00448 : List CellEndpoint := [
  ⟨5114217,5318703⟩,
  ⟨5113313,5317829⟩,
  ⟨5112410,5316957⟩,
  ⟨5111510,5316087⟩,
  ⟨5110611,5315219⟩,
  ⟨5109715,5314353⟩,
  ⟨5108820,5313489⟩,
  ⟨5107928,5312626⟩,
  ⟨5107037,5311766⟩,
  ⟨5106149,5310908⟩,
  ⟨5105262,5310051⟩,
  ⟨5104377,5309196⟩,
  ⟨5103495,5308343⟩,
  ⟨5102614,5307492⟩,
  ⟨5101735,5306643⟩,
  ⟨5100858,5305796⟩,
  ⟨5099982,5304951⟩,
  ⟨5099109,5304107⟩,
  ⟨5098238,5303265⟩,
  ⟨5097368,5302425⟩,
  ⟨5096500,5301587⟩,
  ⟨5095634,5300751⟩,
  ⟨5094770,5299916⟩,
  ⟨5093908,5299083⟩,
  ⟨5093048,5298252⟩,
  ⟨5092189,5297423⟩,
  ⟨5091332,5296595⟩,
  ⟨5090477,5295770⟩,
  ⟨5089624,5294946⟩,
  ⟨5088773,5294123⟩,
  ⟨5087923,5293303⟩,
  ⟨5087075,5292484⟩
]

theorem screenB546400Block00416_00448 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00416 screenB546400Boundary00448 screenB546400Rows00416_00448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 416 screenB546400Rows00416_00448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows00448_00480 : List CellEndpoint := [
  ⟨5086229,5291667⟩,
  ⟨5085385,5290851⟩,
  ⟨5084542,5290038⟩,
  ⟨5083701,5289226⟩,
  ⟨5082862,5288415⟩,
  ⟨5082025,5287607⟩,
  ⟨5081189,5286800⟩,
  ⟨5080355,5285994⟩,
  ⟨5079523,5285191⟩,
  ⟨5078692,5284388⟩,
  ⟨5077863,5283588⟩,
  ⟨5077036,5282789⟩,
  ⟨5076210,5281992⟩,
  ⟨5075387,5281197⟩,
  ⟨5074564,5280403⟩,
  ⟨5073744,5279610⟩,
  ⟨5072925,5278820⟩,
  ⟨5072107,5278030⟩,
  ⟨5071292,5277243⟩,
  ⟨5070478,5276457⟩,
  ⟨5069665,5275673⟩,
  ⟨5068854,5274890⟩,
  ⟨5068045,5274108⟩,
  ⟨5067237,5273329⟩,
  ⟨5066431,5272551⟩,
  ⟨5065627,5271774⟩,
  ⟨5064824,5270999⟩,
  ⟨5064023,5270225⟩,
  ⟨5063223,5269453⟩,
  ⟨5062425,5268683⟩,
  ⟨5061628,5267914⟩,
  ⟨5060833,5267146⟩
]

theorem screenB546400Block00448_00480 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00448 screenB546400Boundary00480 screenB546400Rows00448_00480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 448 screenB546400Rows00448_00480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows00480_00512 : List CellEndpoint := [
  ⟨5060039,5266380⟩,
  ⟨5059247,5265615⟩,
  ⟨5058457,5264852⟩,
  ⟨5057668,5264091⟩,
  ⟨5056880,5263331⟩,
  ⟨5056094,5262572⟩,
  ⟨5055310,5261815⟩,
  ⟨5054527,5261059⟩,
  ⟨5053745,5260305⟩,
  ⟨5052965,5259552⟩,
  ⟨5052187,5258801⟩,
  ⟨5051410,5258051⟩,
  ⟨5050634,5257302⟩,
  ⟨5049860,5256555⟩,
  ⟨5049087,5255809⟩,
  ⟨5048316,5255065⟩,
  ⟨5047546,5254322⟩,
  ⟨5046778,5253580⟩,
  ⟨5046011,5252840⟩,
  ⟨5045245,5252102⟩,
  ⟨5044481,5251364⟩,
  ⟨5043719,5250628⟩,
  ⟨5042957,5249894⟩,
  ⟨5042198,5249161⟩,
  ⟨5041439,5248429⟩,
  ⟨5040682,5247698⟩,
  ⟨5039926,5246969⟩,
  ⟨5039172,5246241⟩,
  ⟨5038419,5245515⟩,
  ⟨5037668,5244790⟩,
  ⟨5036918,5244066⟩,
  ⟨5036169,5243343⟩
]

theorem screenB546400Block00480_00512 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00480 screenB546400Boundary00512 screenB546400Rows00480_00512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 480 screenB546400Rows00480_00512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows00512_00544 : List CellEndpoint := [
  ⟨5035421,5242622⟩,
  ⟨5034675,5241902⟩,
  ⟨5033931,5241184⟩,
  ⟨5033187,5240466⟩,
  ⟨5032445,5239751⟩,
  ⟨5031704,5239036⟩,
  ⟨5030965,5238323⟩,
  ⟨5030227,5237610⟩,
  ⟨5029490,5236900⟩,
  ⟨5028755,5236190⟩,
  ⟨5028021,5235482⟩,
  ⟨5027288,5234775⟩,
  ⟨5026556,5234069⟩,
  ⟨5025826,5233365⟩,
  ⟨5025097,5232662⟩,
  ⟨5024369,5231960⟩,
  ⟨5023643,5231259⟩,
  ⟨5022918,5230559⟩,
  ⟨5022194,5229861⟩,
  ⟨5021471,5229164⟩,
  ⟨5020750,5228468⟩,
  ⟨5020030,5227774⟩,
  ⟨5019311,5227080⟩,
  ⟨5018594,5226388⟩,
  ⟨5017877,5225697⟩,
  ⟨5017162,5225008⟩,
  ⟨5016448,5224319⟩,
  ⟨5015736,5223632⟩,
  ⟨5015024,5222945⟩,
  ⟨5014314,5222261⟩,
  ⟨5013605,5221577⟩,
  ⟨5012897,5220894⟩
]

theorem screenB546400Block00512_00544 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00512 screenB546400Boundary00544 screenB546400Rows00512_00544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 512 screenB546400Rows00512_00544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows00544_00576 : List CellEndpoint := [
  ⟨5012191,5220213⟩,
  ⟨5011486,5219532⟩,
  ⟨5010781,5218853⟩,
  ⟨5010078,5218175⟩,
  ⟨5009377,5217499⟩,
  ⟨5008676,5216823⟩,
  ⟨5007977,5216148⟩,
  ⟨5007279,5215475⟩,
  ⟨5006581,5214803⟩,
  ⟨5005886,5214132⟩,
  ⟨5005191,5213462⟩,
  ⟨5004497,5212793⟩,
  ⟨5003805,5212125⟩,
  ⟨5003114,5211459⟩,
  ⟨5002424,5210793⟩,
  ⟨5001735,5210129⟩,
  ⟨5001047,5209466⟩,
  ⟨5000360,5208804⟩,
  ⟨4999675,5208143⟩,
  ⟨4998990,5207483⟩,
  ⟨4998307,5206824⟩,
  ⟨4997625,5206166⟩,
  ⟨4996944,5205509⟩,
  ⟨4996264,5204854⟩,
  ⟨4995585,5204199⟩,
  ⟨4994907,5203546⟩,
  ⟨4994231,5202893⟩,
  ⟨4993555,5202242⟩,
  ⟨4992881,5201592⟩,
  ⟨4992207,5200943⟩,
  ⟨4991535,5200295⟩,
  ⟨4990864,5199648⟩
]

theorem screenB546400Block00544_00576 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00544 screenB546400Boundary00576 screenB546400Rows00544_00576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 544 screenB546400Rows00544_00576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows00576_00608 : List CellEndpoint := [
  ⟨4990194,5199002⟩,
  ⟨4989525,5198357⟩,
  ⟨4988857,5197713⟩,
  ⟨4988190,5197070⟩,
  ⟨4987524,5196428⟩,
  ⟨4986860,5195787⟩,
  ⟨4986196,5195147⟩,
  ⟨4985533,5194509⟩,
  ⟨4984872,5193871⟩,
  ⟨4984211,5193234⟩,
  ⟨4983552,5192598⟩,
  ⟨4982893,5191964⟩,
  ⟨4982236,5191330⟩,
  ⟨4981580,5190697⟩,
  ⟨4980924,5190066⟩,
  ⟨4980270,5189435⟩,
  ⟨4979617,5188805⟩,
  ⟨4978964,5188177⟩,
  ⟨4978313,5187549⟩,
  ⟨4977663,5186922⟩,
  ⟨4977014,5186296⟩,
  ⟨4976366,5185672⟩,
  ⟨4975718,5185048⟩,
  ⟨4975072,5184425⟩,
  ⟨4974427,5183803⟩,
  ⟨4973783,5183182⟩,
  ⟨4973140,5182562⟩,
  ⟨4972497,5181943⟩,
  ⟨4971856,5181325⟩,
  ⟨4971216,5180708⟩,
  ⟨4970577,5180092⟩,
  ⟨4969938,5179477⟩
]

theorem screenB546400Block00576_00608 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00576 screenB546400Boundary00608 screenB546400Rows00576_00608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 576 screenB546400Rows00576_00608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows00608_00640 : List CellEndpoint := [
  ⟨4969301,5178863⟩,
  ⟨4968665,5178249⟩,
  ⟨4968029,5177637⟩,
  ⟨4967395,5177026⟩,
  ⟨4966761,5176415⟩,
  ⟨4966129,5175806⟩,
  ⟨4965497,5175197⟩,
  ⟨4964867,5174589⟩,
  ⟨4964237,5173983⟩,
  ⟨4963608,5173377⟩,
  ⟨4962981,5172772⟩,
  ⟨4962354,5172168⟩,
  ⟨4961728,5171565⟩,
  ⟨4961103,5170963⟩,
  ⟨4960479,5170361⟩,
  ⟨4959856,5169761⟩,
  ⟨4959234,5169161⟩,
  ⟨4958612,5168563⟩,
  ⟨4957992,5167965⟩,
  ⟨4957373,5167368⟩,
  ⟨4956754,5166772⟩,
  ⟨4956137,5166177⟩,
  ⟨4955520,5165583⟩,
  ⟨4954904,5164990⟩,
  ⟨4954289,5164397⟩,
  ⟨4953675,5163806⟩,
  ⟨4953062,5163215⟩,
  ⟨4952450,5162625⟩,
  ⟨4951839,5162036⟩,
  ⟨4951228,5161448⟩,
  ⟨4950619,5160861⟩,
  ⟨4950010,5160275⟩
]

theorem screenB546400Block00608_00640 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00608 screenB546400Boundary00640 screenB546400Rows00608_00640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 608 screenB546400Rows00608_00640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows00640_00672 : List CellEndpoint := [
  ⟨4949402,5159689⟩,
  ⟨4948795,5159104⟩,
  ⟨4948189,5158521⟩,
  ⟨4947584,5157938⟩,
  ⟨4946980,5157356⟩,
  ⟨4946377,5156774⟩,
  ⟨4945774,5156194⟩,
  ⟨4945172,5155614⟩,
  ⟨4944572,5155035⟩,
  ⟨4943972,5154458⟩,
  ⟨4943373,5153880⟩,
  ⟨4942774,5153304⟩,
  ⟨4942177,5152729⟩,
  ⟨4941580,5152154⟩,
  ⟨4940985,5151580⟩,
  ⟨4940390,5151007⟩,
  ⟨4939796,5150435⟩,
  ⟨4939203,5149864⟩,
  ⟨4938610,5149293⟩,
  ⟨4938019,5148723⟩,
  ⟨4937428,5148154⟩,
  ⟨4936838,5147586⟩,
  ⟨4936249,5147019⟩,
  ⟨4935661,5146452⟩,
  ⟨4935074,5145887⟩,
  ⟨4934487,5145322⟩,
  ⟨4933901,5144758⟩,
  ⟨4933316,5144194⟩,
  ⟨4932732,5143632⟩,
  ⟨4932149,5143070⟩,
  ⟨4931566,5142509⟩,
  ⟨4930985,5141948⟩
]

theorem screenB546400Block00640_00672 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00640 screenB546400Boundary00672 screenB546400Rows00640_00672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 640 screenB546400Rows00640_00672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows00672_00704 : List CellEndpoint := [
  ⟨4930404,5141389⟩,
  ⟨4929824,5140830⟩,
  ⟨4929244,5140272⟩,
  ⟨4928666,5139715⟩,
  ⟨4928088,5139159⟩,
  ⟨4927511,5138603⟩,
  ⟨4926935,5138048⟩,
  ⟨4926360,5137494⟩,
  ⟨4925785,5136941⟩,
  ⟨4925211,5136388⟩,
  ⟨4924638,5135837⟩,
  ⟨4924066,5135286⟩,
  ⟨4923495,5134735⟩,
  ⟨4922924,5134186⟩,
  ⟨4922354,5133637⟩,
  ⟨4921785,5133089⟩,
  ⟨4921216,5132541⟩,
  ⟨4920649,5131995⟩,
  ⟨4920082,5131449⟩,
  ⟨4919516,5130904⟩,
  ⟨4918950,5130360⟩,
  ⟨4918386,5129816⟩,
  ⟨4917822,5129273⟩,
  ⟨4917259,5128731⟩,
  ⟨4916696,5128189⟩,
  ⟨4916135,5127649⟩,
  ⟨4915574,5127109⟩,
  ⟨4915014,5126569⟩,
  ⟨4914455,5126031⟩,
  ⟨4913896,5125493⟩,
  ⟨4913338,5124956⟩,
  ⟨4912781,5124419⟩
]

theorem screenB546400Block00672_00704 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00672 screenB546400Boundary00704 screenB546400Rows00672_00704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 672 screenB546400Rows00672_00704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows00704_00736 : List CellEndpoint := [
  ⟨4912224,5123883⟩,
  ⟨4911669,5123348⟩,
  ⟨4911114,5122814⟩,
  ⟨4910559,5122281⟩,
  ⟨4910006,5121748⟩,
  ⟨4909453,5121215⟩,
  ⟨4908901,5120684⟩,
  ⟨4908350,5120153⟩,
  ⟨4907799,5119623⟩,
  ⟨4907249,5119094⟩,
  ⟨4906700,5118565⟩,
  ⟨4906151,5118037⟩,
  ⟨4905604,5117509⟩,
  ⟨4905056,5116983⟩,
  ⟨4904510,5116457⟩,
  ⟨4903964,5115931⟩,
  ⟨4903419,5115407⟩,
  ⟨4902875,5114883⟩,
  ⟨4902331,5114360⟩,
  ⟨4901789,5113837⟩,
  ⟨4901246,5113315⟩,
  ⟨4900705,5112794⟩,
  ⟨4900164,5112273⟩,
  ⟨4899624,5111753⟩,
  ⟨4899084,5111234⟩,
  ⟨4898546,5110716⟩,
  ⟨4898008,5110198⟩,
  ⟨4897470,5109680⟩,
  ⟨4896933,5109164⟩,
  ⟨4896397,5108648⟩,
  ⟨4895862,5108132⟩,
  ⟨4895327,5107618⟩
]

theorem screenB546400Block00704_00736 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00704 screenB546400Boundary00736 screenB546400Rows00704_00736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 704 screenB546400Rows00704_00736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows00736_00768 : List CellEndpoint := [
  ⟨4894793,5107104⟩,
  ⟨4894260,5106590⟩,
  ⟨4893727,5106078⟩,
  ⟨4893195,5105566⟩,
  ⟨4892664,5105054⟩,
  ⟨4892133,5104544⟩,
  ⟨4891603,5104033⟩,
  ⟨4891074,5103524⟩,
  ⟨4890545,5103015⟩,
  ⟨4890017,5102507⟩,
  ⟨4889490,5101999⟩,
  ⟨4888963,5101492⟩,
  ⟨4888437,5100986⟩,
  ⟨4887911,5100480⟩,
  ⟨4887387,5099975⟩,
  ⟨4886862,5099471⟩,
  ⟨4886339,5098967⟩,
  ⟨4885816,5098464⟩,
  ⟨4885294,5097961⟩,
  ⟨4884772,5097459⟩,
  ⟨4884251,5096958⟩,
  ⟨4883731,5096457⟩,
  ⟨4883211,5095957⟩,
  ⟨4882692,5095458⟩,
  ⟨4882174,5094959⟩,
  ⟨4881656,5094461⟩,
  ⟨4881139,5093963⟩,
  ⟨4880622,5093466⟩,
  ⟨4880106,5092970⟩,
  ⟨4879591,5092474⟩,
  ⟨4879076,5091979⟩,
  ⟨4878562,5091484⟩
]

theorem screenB546400Block00736_00768 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00736 screenB546400Boundary00768 screenB546400Rows00736_00768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 736 screenB546400Rows00736_00768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows00768_00800 : List CellEndpoint := [
  ⟨4878049,5090990⟩,
  ⟨4877536,5090497⟩,
  ⟨4877024,5090004⟩,
  ⟨4876512,5089511⟩,
  ⟨4876001,5089020⟩,
  ⟨4875491,5088529⟩,
  ⟨4874981,5088038⟩,
  ⟨4874472,5087548⟩,
  ⟨4873964,5087059⟩,
  ⟨4873456,5086571⟩,
  ⟨4872948,5086082⟩,
  ⟨4872442,5085595⟩,
  ⟨4871936,5085108⟩,
  ⟨4871430,5084622⟩,
  ⟨4870925,5084136⟩,
  ⟨4870421,5083651⟩,
  ⟨4869917,5083166⟩,
  ⟨4869414,5082682⟩,
  ⟨4868911,5082198⟩,
  ⟨4868409,5081716⟩,
  ⟨4867908,5081233⟩,
  ⟨4867407,5080751⟩,
  ⟨4866907,5080270⟩,
  ⟨4866408,5079790⟩,
  ⟨4865908,5079310⟩,
  ⟨4865410,5078830⟩,
  ⟨4864912,5078351⟩,
  ⟨4864415,5077873⟩,
  ⟨4863918,5077395⟩,
  ⟨4863422,5076918⟩,
  ⟨4862926,5076441⟩,
  ⟨4862431,5075965⟩
]

theorem screenB546400Block00768_00800 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00768 screenB546400Boundary00800 screenB546400Rows00768_00800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 768 screenB546400Rows00768_00800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows00800_00832 : List CellEndpoint := [
  ⟨4861937,5075489⟩,
  ⟨4861443,5075014⟩,
  ⟨4860950,5074540⟩,
  ⟨4860457,5074066⟩,
  ⟨4859965,5073592⟩,
  ⟨4859473,5073119⟩,
  ⟨4858982,5072647⟩,
  ⟨4858492,5072175⟩,
  ⟨4858002,5071704⟩,
  ⟨4857513,5071233⟩,
  ⟨4857024,5070763⟩,
  ⟨4856536,5070294⟩,
  ⟨4856048,5069825⟩,
  ⟨4855561,5069356⟩,
  ⟨4855074,5068888⟩,
  ⟨4854588,5068421⟩,
  ⟨4854103,5067954⟩,
  ⟨4853618,5067487⟩,
  ⟨4853134,5067021⟩,
  ⟨4852650,5066556⟩,
  ⟨4852167,5066091⟩,
  ⟨4851684,5065627⟩,
  ⟨4851202,5065163⟩,
  ⟨4850720,5064700⟩,
  ⟨4850239,5064237⟩,
  ⟨4849758,5063775⟩,
  ⟨4849278,5063314⟩,
  ⟨4848799,5062852⟩,
  ⟨4848320,5062392⟩,
  ⟨4847842,5061932⟩,
  ⟨4847364,5061472⟩,
  ⟨4846886,5061013⟩
]

theorem screenB546400Block00800_00832 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00800 screenB546400Boundary00832 screenB546400Rows00800_00832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 800 screenB546400Rows00800_00832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows00832_00864 : List CellEndpoint := [
  ⟨4846409,5060554⟩,
  ⟨4845933,5060096⟩,
  ⟨4845457,5059639⟩,
  ⟨4844982,5059182⟩,
  ⟨4844507,5058725⟩,
  ⟨4844033,5058269⟩,
  ⟨4843560,5057814⟩,
  ⟨4843086,5057359⟩,
  ⟨4842614,5056904⟩,
  ⟨4842142,5056450⟩,
  ⟨4841670,5055997⟩,
  ⟨4841199,5055544⟩,
  ⟨4840728,5055091⟩,
  ⟨4840258,5054639⟩,
  ⟨4839789,5054188⟩,
  ⟨4839320,5053737⟩,
  ⟨4838851,5053286⟩,
  ⟨4838383,5052836⟩,
  ⟨4837916,5052387⟩,
  ⟨4837449,5051938⟩,
  ⟨4836982,5051489⟩,
  ⟨4836516,5051041⟩,
  ⟨4836051,5050594⟩,
  ⟨4835586,5050147⟩,
  ⟨4835121,5049700⟩,
  ⟨4834657,5049254⟩,
  ⟨4834194,5048808⟩,
  ⟨4833731,5048363⟩,
  ⟨4833269,5047918⟩,
  ⟨4832807,5047474⟩,
  ⟨4832345,5047031⟩,
  ⟨4831884,5046587⟩
]

theorem screenB546400Block00832_00864 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00832 screenB546400Boundary00864 screenB546400Rows00832_00864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 832 screenB546400Rows00832_00864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows00864_00896 : List CellEndpoint := [
  ⟨4831424,5046145⟩,
  ⟨4830964,5045702⟩,
  ⟨4830504,5045261⟩,
  ⟨4830045,5044819⟩,
  ⟨4829586,5044378⟩,
  ⟨4829128,5043938⟩,
  ⟨4828671,5043498⟩,
  ⟨4828214,5043059⟩,
  ⟨4827757,5042620⟩,
  ⟨4827301,5042181⟩,
  ⟨4826845,5041743⟩,
  ⟨4826390,5041306⟩,
  ⟨4825936,5040869⟩,
  ⟨4825481,5040432⟩,
  ⟨4825028,5039996⟩,
  ⟨4824574,5039560⟩,
  ⟨4824122,5039125⟩,
  ⟨4823669,5038690⟩,
  ⟨4823218,5038256⟩,
  ⟨4822766,5037822⟩,
  ⟨4822315,5037388⟩,
  ⟨4821865,5036955⟩,
  ⟨4821415,5036523⟩,
  ⟨4820965,5036091⟩,
  ⟨4820516,5035659⟩,
  ⟨4820068,5035228⟩,
  ⟨4819620,5034797⟩,
  ⟨4819172,5034367⟩,
  ⟨4818725,5033937⟩,
  ⟨4818278,5033508⟩,
  ⟨4817832,5033079⟩,
  ⟨4817386,5032650⟩
]

theorem screenB546400Block00864_00896 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00864 screenB546400Boundary00896 screenB546400Rows00864_00896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 864 screenB546400Rows00864_00896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows00896_00928 : List CellEndpoint := [
  ⟨4816941,5032222⟩,
  ⟨4816496,5031795⟩,
  ⟨4816052,5031368⟩,
  ⟨4815608,5030941⟩,
  ⟨4815164,5030515⟩,
  ⟨4814721,5030089⟩,
  ⟨4814279,5029664⟩,
  ⟨4813837,5029239⟩,
  ⟨4813395,5028814⟩,
  ⟨4812954,5028390⟩,
  ⟨4812513,5027966⟩,
  ⟨4812073,5027543⟩,
  ⟨4811633,5027120⟩,
  ⟨4811193,5026698⟩,
  ⟨4810755,5026276⟩,
  ⟨4810316,5025855⟩,
  ⟨4809878,5025434⟩,
  ⟨4809440,5025013⟩,
  ⟨4809003,5024593⟩,
  ⟨4808566,5024173⟩,
  ⟨4808130,5023754⟩,
  ⟨4807694,5023335⟩,
  ⟨4807259,5022916⟩,
  ⟨4806824,5022498⟩,
  ⟨4806389,5022081⟩,
  ⟨4805955,5021663⟩,
  ⟨4805521,5021247⟩,
  ⟨4805088,5020830⟩,
  ⟨4804655,5020414⟩,
  ⟨4804223,5019999⟩,
  ⟨4803791,5019584⟩,
  ⟨4803359,5019169⟩
]

theorem screenB546400Block00896_00928 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00896 screenB546400Boundary00928 screenB546400Rows00896_00928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 896 screenB546400Rows00896_00928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows00928_00960 : List CellEndpoint := [
  ⟨4802928,5018755⟩,
  ⟨4802497,5018341⟩,
  ⟨4802067,5017927⟩,
  ⟨4801637,5017514⟩,
  ⟨4801208,5017102⟩,
  ⟨4800779,5016689⟩,
  ⟨4800350,5016278⟩,
  ⟨4799922,5015866⟩,
  ⟨4799494,5015455⟩,
  ⟨4799067,5015045⟩,
  ⟨4798640,5014634⟩,
  ⟨4798214,5014225⟩,
  ⟨4797788,5013815⟩,
  ⟨4797362,5013406⟩,
  ⟨4796937,5012998⟩,
  ⟨4796512,5012590⟩,
  ⟨4796088,5012182⟩,
  ⟨4795664,5011774⟩,
  ⟨4795240,5011367⟩,
  ⟨4794817,5010961⟩,
  ⟨4794394,5010555⟩,
  ⟨4793972,5010149⟩,
  ⟨4793550,5009744⟩,
  ⟨4793129,5009339⟩,
  ⟨4792707,5008934⟩,
  ⟨4792287,5008530⟩,
  ⟨4791866,5008126⟩,
  ⟨4791447,5007723⟩,
  ⟨4791027,5007320⟩,
  ⟨4790608,5006917⟩,
  ⟨4790189,5006515⟩,
  ⟨4789771,5006113⟩
]

theorem screenB546400Block00928_00960 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00928 screenB546400Boundary00960 screenB546400Rows00928_00960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 928 screenB546400Rows00928_00960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows00960_00992 : List CellEndpoint := [
  ⟨4789353,5005711⟩,
  ⟨4788936,5005310⟩,
  ⟨4788519,5004910⟩,
  ⟨4788102,5004509⟩,
  ⟨4787686,5004110⟩,
  ⟨4787270,5003710⟩,
  ⟨4786855,5003311⟩,
  ⟨4786440,5002912⟩,
  ⟨4786025,5002514⟩,
  ⟨4785611,5002116⟩,
  ⟨4785197,5001718⟩,
  ⟨4784783,5001321⟩,
  ⟨4784370,5000924⟩,
  ⟨4783957,5000528⟩,
  ⟨4783545,5000132⟩,
  ⟨4783133,4999736⟩,
  ⟨4782722,4999340⟩,
  ⟨4782310,4998946⟩,
  ⟨4781900,4998551⟩,
  ⟨4781489,4998157⟩,
  ⟨4781079,4997763⟩,
  ⟨4780670,4997369⟩,
  ⟨4780261,4996976⟩,
  ⟨4779852,4996584⟩,
  ⟨4779443,4996191⟩,
  ⟨4779035,4995799⟩,
  ⟨4778627,4995408⟩,
  ⟨4778220,4995016⟩,
  ⟨4777813,4994626⟩,
  ⟨4777407,4994235⟩,
  ⟨4777001,4993845⟩,
  ⟨4776595,4993455⟩
]

theorem screenB546400Block00960_00992 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00960 screenB546400Boundary00992 screenB546400Rows00960_00992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 960 screenB546400Rows00960_00992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows00992_01024 : List CellEndpoint := [
  ⟨4776189,4993066⟩,
  ⟨4775784,4992677⟩,
  ⟨4775380,4992288⟩,
  ⟨4774975,4991900⟩,
  ⟨4774571,4991512⟩,
  ⟨4774168,4991124⟩,
  ⟨4773765,4990737⟩,
  ⟨4773362,4990350⟩,
  ⟨4772959,4989963⟩,
  ⟨4772557,4989577⟩,
  ⟨4772156,4989192⟩,
  ⟨4771754,4988806⟩,
  ⟨4771353,4988421⟩,
  ⟨4770953,4988036⟩,
  ⟨4770553,4987652⟩,
  ⟨4770153,4987268⟩,
  ⟨4769753,4986884⟩,
  ⟨4769354,4986501⟩,
  ⟨4768955,4986118⟩,
  ⟨4768557,4985735⟩,
  ⟨4768159,4985353⟩,
  ⟨4767761,4984971⟩,
  ⟨4767364,4984590⟩,
  ⟨4766967,4984208⟩,
  ⟨4766571,4983827⟩,
  ⟨4766174,4983447⟩,
  ⟨4765778,4983067⟩,
  ⟨4765383,4982687⟩,
  ⟨4764988,4982307⟩,
  ⟨4764593,4981928⟩,
  ⟨4764199,4981550⟩,
  ⟨4763804,4981171⟩
]

theorem screenB546400Block00992_01024 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00992 screenB546400Boundary01024 screenB546400Rows00992_01024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 992 screenB546400Rows00992_01024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows00000_00064 : List CellEndpoint := screenB546400Rows00000_00032++screenB546400Rows00032_00064
theorem screenB546400Block00000_00064 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00000 screenB546400Boundary00064 screenB546400Rows00000_00064 :=
  screenB546400Block00000_00032.append screenB546400Block00032_00064

def screenB546400Rows00064_00128 : List CellEndpoint := screenB546400Rows00064_00096++screenB546400Rows00096_00128
theorem screenB546400Block00064_00128 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00064 screenB546400Boundary00128 screenB546400Rows00064_00128 :=
  screenB546400Block00064_00096.append screenB546400Block00096_00128

def screenB546400Rows00000_00128 : List CellEndpoint := screenB546400Rows00000_00064++screenB546400Rows00064_00128
theorem screenB546400Block00000_00128 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00000 screenB546400Boundary00128 screenB546400Rows00000_00128 :=
  screenB546400Block00000_00064.append screenB546400Block00064_00128

def screenB546400Rows00128_00192 : List CellEndpoint := screenB546400Rows00128_00160++screenB546400Rows00160_00192
theorem screenB546400Block00128_00192 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00128 screenB546400Boundary00192 screenB546400Rows00128_00192 :=
  screenB546400Block00128_00160.append screenB546400Block00160_00192

def screenB546400Rows00192_00256 : List CellEndpoint := screenB546400Rows00192_00224++screenB546400Rows00224_00256
theorem screenB546400Block00192_00256 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00192 screenB546400Boundary00256 screenB546400Rows00192_00256 :=
  screenB546400Block00192_00224.append screenB546400Block00224_00256

def screenB546400Rows00128_00256 : List CellEndpoint := screenB546400Rows00128_00192++screenB546400Rows00192_00256
theorem screenB546400Block00128_00256 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00128 screenB546400Boundary00256 screenB546400Rows00128_00256 :=
  screenB546400Block00128_00192.append screenB546400Block00192_00256

def screenB546400Rows00000_00256 : List CellEndpoint := screenB546400Rows00000_00128++screenB546400Rows00128_00256
theorem screenB546400Block00000_00256 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00000 screenB546400Boundary00256 screenB546400Rows00000_00256 :=
  screenB546400Block00000_00128.append screenB546400Block00128_00256

def screenB546400Rows00256_00320 : List CellEndpoint := screenB546400Rows00256_00288++screenB546400Rows00288_00320
theorem screenB546400Block00256_00320 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00256 screenB546400Boundary00320 screenB546400Rows00256_00320 :=
  screenB546400Block00256_00288.append screenB546400Block00288_00320

def screenB546400Rows00320_00384 : List CellEndpoint := screenB546400Rows00320_00352++screenB546400Rows00352_00384
theorem screenB546400Block00320_00384 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00320 screenB546400Boundary00384 screenB546400Rows00320_00384 :=
  screenB546400Block00320_00352.append screenB546400Block00352_00384

def screenB546400Rows00256_00384 : List CellEndpoint := screenB546400Rows00256_00320++screenB546400Rows00320_00384
theorem screenB546400Block00256_00384 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00256 screenB546400Boundary00384 screenB546400Rows00256_00384 :=
  screenB546400Block00256_00320.append screenB546400Block00320_00384

def screenB546400Rows00384_00448 : List CellEndpoint := screenB546400Rows00384_00416++screenB546400Rows00416_00448
theorem screenB546400Block00384_00448 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00384 screenB546400Boundary00448 screenB546400Rows00384_00448 :=
  screenB546400Block00384_00416.append screenB546400Block00416_00448

def screenB546400Rows00448_00512 : List CellEndpoint := screenB546400Rows00448_00480++screenB546400Rows00480_00512
theorem screenB546400Block00448_00512 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00448 screenB546400Boundary00512 screenB546400Rows00448_00512 :=
  screenB546400Block00448_00480.append screenB546400Block00480_00512

def screenB546400Rows00384_00512 : List CellEndpoint := screenB546400Rows00384_00448++screenB546400Rows00448_00512
theorem screenB546400Block00384_00512 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00384 screenB546400Boundary00512 screenB546400Rows00384_00512 :=
  screenB546400Block00384_00448.append screenB546400Block00448_00512

def screenB546400Rows00256_00512 : List CellEndpoint := screenB546400Rows00256_00384++screenB546400Rows00384_00512
theorem screenB546400Block00256_00512 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00256 screenB546400Boundary00512 screenB546400Rows00256_00512 :=
  screenB546400Block00256_00384.append screenB546400Block00384_00512

def screenB546400Rows00000_00512 : List CellEndpoint := screenB546400Rows00000_00256++screenB546400Rows00256_00512
theorem screenB546400Block00000_00512 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00000 screenB546400Boundary00512 screenB546400Rows00000_00512 :=
  screenB546400Block00000_00256.append screenB546400Block00256_00512

def screenB546400Rows00512_00576 : List CellEndpoint := screenB546400Rows00512_00544++screenB546400Rows00544_00576
theorem screenB546400Block00512_00576 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00512 screenB546400Boundary00576 screenB546400Rows00512_00576 :=
  screenB546400Block00512_00544.append screenB546400Block00544_00576

def screenB546400Rows00576_00640 : List CellEndpoint := screenB546400Rows00576_00608++screenB546400Rows00608_00640
theorem screenB546400Block00576_00640 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00576 screenB546400Boundary00640 screenB546400Rows00576_00640 :=
  screenB546400Block00576_00608.append screenB546400Block00608_00640

def screenB546400Rows00512_00640 : List CellEndpoint := screenB546400Rows00512_00576++screenB546400Rows00576_00640
theorem screenB546400Block00512_00640 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00512 screenB546400Boundary00640 screenB546400Rows00512_00640 :=
  screenB546400Block00512_00576.append screenB546400Block00576_00640

def screenB546400Rows00640_00704 : List CellEndpoint := screenB546400Rows00640_00672++screenB546400Rows00672_00704
theorem screenB546400Block00640_00704 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00640 screenB546400Boundary00704 screenB546400Rows00640_00704 :=
  screenB546400Block00640_00672.append screenB546400Block00672_00704

def screenB546400Rows00704_00768 : List CellEndpoint := screenB546400Rows00704_00736++screenB546400Rows00736_00768
theorem screenB546400Block00704_00768 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00704 screenB546400Boundary00768 screenB546400Rows00704_00768 :=
  screenB546400Block00704_00736.append screenB546400Block00736_00768

def screenB546400Rows00640_00768 : List CellEndpoint := screenB546400Rows00640_00704++screenB546400Rows00704_00768
theorem screenB546400Block00640_00768 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00640 screenB546400Boundary00768 screenB546400Rows00640_00768 :=
  screenB546400Block00640_00704.append screenB546400Block00704_00768

def screenB546400Rows00512_00768 : List CellEndpoint := screenB546400Rows00512_00640++screenB546400Rows00640_00768
theorem screenB546400Block00512_00768 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00512 screenB546400Boundary00768 screenB546400Rows00512_00768 :=
  screenB546400Block00512_00640.append screenB546400Block00640_00768

def screenB546400Rows00768_00832 : List CellEndpoint := screenB546400Rows00768_00800++screenB546400Rows00800_00832
theorem screenB546400Block00768_00832 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00768 screenB546400Boundary00832 screenB546400Rows00768_00832 :=
  screenB546400Block00768_00800.append screenB546400Block00800_00832

def screenB546400Rows00832_00896 : List CellEndpoint := screenB546400Rows00832_00864++screenB546400Rows00864_00896
theorem screenB546400Block00832_00896 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00832 screenB546400Boundary00896 screenB546400Rows00832_00896 :=
  screenB546400Block00832_00864.append screenB546400Block00864_00896

def screenB546400Rows00768_00896 : List CellEndpoint := screenB546400Rows00768_00832++screenB546400Rows00832_00896
theorem screenB546400Block00768_00896 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00768 screenB546400Boundary00896 screenB546400Rows00768_00896 :=
  screenB546400Block00768_00832.append screenB546400Block00832_00896

def screenB546400Rows00896_00960 : List CellEndpoint := screenB546400Rows00896_00928++screenB546400Rows00928_00960
theorem screenB546400Block00896_00960 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00896 screenB546400Boundary00960 screenB546400Rows00896_00960 :=
  screenB546400Block00896_00928.append screenB546400Block00928_00960

def screenB546400Rows00960_01024 : List CellEndpoint := screenB546400Rows00960_00992++screenB546400Rows00992_01024
theorem screenB546400Block00960_01024 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00960 screenB546400Boundary01024 screenB546400Rows00960_01024 :=
  screenB546400Block00960_00992.append screenB546400Block00992_01024

def screenB546400Rows00896_01024 : List CellEndpoint := screenB546400Rows00896_00960++screenB546400Rows00960_01024
theorem screenB546400Block00896_01024 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00896 screenB546400Boundary01024 screenB546400Rows00896_01024 :=
  screenB546400Block00896_00960.append screenB546400Block00960_01024

def screenB546400Rows00768_01024 : List CellEndpoint := screenB546400Rows00768_00896++screenB546400Rows00896_01024
theorem screenB546400Block00768_01024 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00768 screenB546400Boundary01024 screenB546400Rows00768_01024 :=
  screenB546400Block00768_00896.append screenB546400Block00896_01024

def screenB546400Rows00512_01024 : List CellEndpoint := screenB546400Rows00512_00768++screenB546400Rows00768_01024
theorem screenB546400Block00512_01024 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00512 screenB546400Boundary01024 screenB546400Rows00512_01024 :=
  screenB546400Block00512_00768.append screenB546400Block00768_01024

def screenB546400Rows00000_01024 : List CellEndpoint := screenB546400Rows00000_00512++screenB546400Rows00512_01024
theorem screenB546400Block00000_01024 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00000 screenB546400Boundary01024 screenB546400Rows00000_01024 :=
  screenB546400Block00000_00512.append screenB546400Block00512_01024

end V8.RealModel.ScreenGrid
