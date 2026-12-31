import V8Math.ScreenA433200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA433200Rows00000_00032 : List CellEndpoint := [
  ⟨7014127,8000000⟩,
  ⟨6817629,7166166⟩,
  ⟨6700119,6973792⟩,
  ⟨6615531,6858855⟩,
  ⟨6549197,6776170⟩,
  ⟨6494518,6711360⟩,
  ⟨6447940,6657958⟩,
  ⟨6407332,6612484⟩,
  ⟨6371307,6572849⟩,
  ⟨6338915,6537697⟩,
  ⟨6309477,6506099⟩,
  ⟨6282487,6477388⟩,
  ⟨6257560,6451070⟩,
  ⟨6234397,6426768⟩,
  ⟨6212759,6404190⟩,
  ⟨6192452,6383102⟩,
  ⟨6173319,6363314⟩,
  ⟨6155228,6344673⟩,
  ⟨6138068,6327050⟩,
  ⟨6121746,6310336⟩,
  ⟨6106183,6294441⟩,
  ⟨6091308,6279286⟩,
  ⟨6077062,6264803⟩,
  ⟨6063393,6250934⟩,
  ⟨6050254,6237629⟩,
  ⟨6037605,6224840⟩,
  ⟨6025410,6212530⟩,
  ⟨6013635,6200663⟩,
  ⟨6002254,6189206⟩,
  ⟨5991238,6178133⟩,
  ⟨5980566,6167417⟩,
  ⟨5970215,6157035⟩
]

theorem screenA433200Block00000_00032 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00000 screenA433200Boundary00032 screenA433200Rows00000_00032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 0 screenA433200Rows00000_00032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows00032_00064 : List CellEndpoint := [
  ⟨5960166,6146967⟩,
  ⟨5950402,6137194⟩,
  ⟨5940906,6127699⟩,
  ⟨5931665,6118465⟩,
  ⟨5922663,6109479⟩,
  ⟨5913888,6100726⟩,
  ⟨5905330,6092196⟩,
  ⟨5896977,6083877⟩,
  ⟨5888820,6075757⟩,
  ⟨5880849,6067829⟩,
  ⟨5873055,6060081⟩,
  ⟨5865431,6052507⟩,
  ⟨5857970,6045099⟩,
  ⟨5850663,6037848⟩,
  ⟨5843506,6030749⟩,
  ⟨5836491,6023795⟩,
  ⟨5829612,6016979⟩,
  ⟨5822866,6010298⟩,
  ⟨5816246,6003744⟩,
  ⟨5809747,5997314⟩,
  ⟨5803366,5991002⟩,
  ⟨5797097,5984804⟩,
  ⟨5790937,5978716⟩,
  ⟨5784882,5972734⟩,
  ⟨5778928,5966854⟩,
  ⟨5773073,5961073⟩,
  ⟨5767311,5955387⟩,
  ⟨5761642,5949794⟩,
  ⟨5756061,5944289⟩,
  ⟨5750565,5938871⟩,
  ⟨5745153,5933537⟩,
  ⟨5739821,5928283⟩
]

theorem screenA433200Block00032_00064 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00032 screenA433200Boundary00064 screenA433200Rows00032_00064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 32 screenA433200Rows00032_00064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows00064_00096 : List CellEndpoint := [
  ⟨5734568,5923108⟩,
  ⟨5729390,5918008⟩,
  ⟨5724285,5912983⟩,
  ⟨5719252,5908029⟩,
  ⟨5714289,5903145⟩,
  ⟨5709393,5898328⟩,
  ⟨5704562,5893577⟩,
  ⟨5699795,5888889⟩,
  ⟨5695090,5884264⟩,
  ⟨5690446,5879699⟩,
  ⟨5685860,5875193⟩,
  ⟨5681332,5870745⟩,
  ⟨5676860,5866352⟩,
  ⟨5672442,5862013⟩,
  ⟨5668077,5857728⟩,
  ⟨5663764,5853494⟩,
  ⟨5659501,5849310⟩,
  ⟨5655288,5845176⟩,
  ⟨5651123,5841090⟩,
  ⟨5647005,5837050⟩,
  ⟨5642933,5833056⟩,
  ⟨5638905,5829108⟩,
  ⟨5634922,5825202⟩,
  ⟨5630982,5821340⟩,
  ⟨5627083,5817519⟩,
  ⟨5623226,5813739⟩,
  ⟨5619409,5809999⟩,
  ⟨5615631,5806298⟩,
  ⟨5611891,5802635⟩,
  ⟨5608189,5799010⟩,
  ⟨5604524,5795421⟩,
  ⟨5600896,5791869⟩
]

theorem screenA433200Block00064_00096 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00064 screenA433200Boundary00096 screenA433200Rows00064_00096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 64 screenA433200Rows00064_00096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows00096_00128 : List CellEndpoint := [
  ⟨5597302,5788351⟩,
  ⟨5593744,5784868⟩,
  ⟨5590219,5781419⟩,
  ⟨5586728,5778003⟩,
  ⟨5583269,5774619⟩,
  ⟨5579843,5771267⟩,
  ⟨5576448,5767946⟩,
  ⟨5573084,5764656⟩,
  ⟨5569750,5761396⟩,
  ⟨5566446,5758165⟩,
  ⟨5563171,5754964⟩,
  ⟨5559925,5751790⟩,
  ⟨5556707,5748645⟩,
  ⟨5553516,5745527⟩,
  ⟨5550353,5742436⟩,
  ⟨5547217,5739371⟩,
  ⟨5544106,5736332⟩,
  ⟨5541022,5733319⟩,
  ⟨5537963,5730331⟩,
  ⟨5534928,5727367⟩,
  ⟨5531919,5724428⟩,
  ⟨5528933,5721513⟩,
  ⟨5525971,5718621⟩,
  ⟨5523032,5715752⟩,
  ⟨5520117,5712905⟩,
  ⟨5517223,5710081⟩,
  ⟨5514352,5707279⟩,
  ⟨5511503,5704498⟩,
  ⟨5508676,5701739⟩,
  ⟨5505869,5699001⟩,
  ⟨5503084,5696283⟩,
  ⟨5500319,5693585⟩
]

theorem screenA433200Block00096_00128 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00096 screenA433200Boundary00128 screenA433200Rows00096_00128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 96 screenA433200Rows00096_00128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows00128_00160 : List CellEndpoint := [
  ⟨5497574,5690908⟩,
  ⟨5494849,5688250⟩,
  ⟨5492143,5685611⟩,
  ⟨5489458,5682992⟩,
  ⟨5486791,5680391⟩,
  ⟨5484142,5677809⟩,
  ⟨5481513,5675245⟩,
  ⟨5478901,5672699⟩,
  ⟨5476308,5670171⟩,
  ⟨5473732,5667660⟩,
  ⟨5471174,5665167⟩,
  ⟨5468633,5662690⟩,
  ⟨5466109,5660230⟩,
  ⟨5463602,5657787⟩,
  ⟨5461111,5655360⟩,
  ⟨5458636,5652949⟩,
  ⟨5456178,5650554⟩,
  ⟨5453735,5648174⟩,
  ⟨5451308,5645810⟩,
  ⟨5448897,5643462⟩,
  ⟨5446501,5641128⟩,
  ⟨5444120,5638809⟩,
  ⟨5441753,5636504⟩,
  ⟨5439402,5634214⟩,
  ⟨5437064,5631938⟩,
  ⟨5434742,5629677⟩,
  ⟨5432433,5627429⟩,
  ⟨5430138,5625195⟩,
  ⟨5427857,5622974⟩,
  ⟨5425589,5620767⟩,
  ⟨5423335,5618573⟩,
  ⟨5421094,5616392⟩
]

theorem screenA433200Block00128_00160 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00128 screenA433200Boundary00160 screenA433200Rows00128_00160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 128 screenA433200Rows00128_00160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows00160_00192 : List CellEndpoint := [
  ⟨5418867,5614224⟩,
  ⟨5416652,5612069⟩,
  ⟨5414450,5609926⟩,
  ⟨5412261,5607795⟩,
  ⟨5410084,5605677⟩,
  ⟨5407919,5603571⟩,
  ⟨5405767,5601477⟩,
  ⟨5403626,5599395⟩,
  ⟨5401498,5597325⟩,
  ⟨5399381,5595266⟩,
  ⟨5397276,5593219⟩,
  ⟨5395183,5591182⟩,
  ⟨5393101,5589157⟩,
  ⟨5391030,5587144⟩,
  ⟨5388970,5585141⟩,
  ⟨5386922,5583148⟩,
  ⟨5384884,5581167⟩,
  ⟨5382857,5579196⟩,
  ⟨5380840,5577236⟩,
  ⟨5378834,5575286⟩,
  ⟨5376839,5573346⟩,
  ⟨5374854,5571416⟩,
  ⟨5372879,5569496⟩,
  ⟨5370914,5567586⟩,
  ⟨5368959,5565686⟩,
  ⟨5367014,5563796⟩,
  ⟨5365079,5561915⟩,
  ⟨5363153,5560044⟩,
  ⟨5361237,5558182⟩,
  ⟨5359330,5556329⟩,
  ⟨5357433,5554486⟩,
  ⟨5355545,5552651⟩
]

theorem screenA433200Block00160_00192 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00160 screenA433200Boundary00192 screenA433200Rows00160_00192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 160 screenA433200Rows00160_00192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows00192_00224 : List CellEndpoint := [
  ⟨5353667,5550826⟩,
  ⟨5351797,5549010⟩,
  ⟨5349936,5547202⟩,
  ⟨5348085,5545403⟩,
  ⟨5346242,5543613⟩,
  ⟨5344408,5541832⟩,
  ⟨5342582,5540058⟩,
  ⟨5340765,5538294⟩,
  ⟨5338957,5536537⟩,
  ⟨5337157,5534789⟩,
  ⟨5335365,5533049⟩,
  ⟨5333582,5531317⟩,
  ⟨5331806,5529593⟩,
  ⟨5330039,5527877⟩,
  ⟨5328280,5526169⟩,
  ⟨5326529,5524469⟩,
  ⟨5324785,5522776⟩,
  ⟨5323049,5521091⟩,
  ⟨5321322,5519414⟩,
  ⟨5319601,5517744⟩,
  ⟨5317889,5516081⟩,
  ⟨5316183,5514426⟩,
  ⟨5314486,5512778⟩,
  ⟨5312795,5511138⟩,
  ⟨5311112,5509504⟩,
  ⟨5309437,5507878⟩,
  ⟨5307768,5506258⟩,
  ⟨5306106,5504646⟩,
  ⟨5304452,5503040⟩,
  ⟨5302804,5501442⟩,
  ⟨5301164,5499850⟩,
  ⟨5299530,5498264⟩
]

theorem screenA433200Block00192_00224 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00192 screenA433200Boundary00224 screenA433200Rows00192_00224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 192 screenA433200Rows00192_00224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows00224_00256 : List CellEndpoint := [
  ⟨5297903,5496686⟩,
  ⟨5296283,5495114⟩,
  ⟨5294670,5493549⟩,
  ⟨5293063,5491990⟩,
  ⟨5291463,5490437⟩,
  ⟨5289869,5488891⟩,
  ⟨5288282,5487352⟩,
  ⟨5286701,5485818⟩,
  ⟨5285126,5484291⟩,
  ⟨5283558,5482770⟩,
  ⟨5281996,5481255⟩,
  ⟨5280441,5479746⟩,
  ⟨5278891,5478243⟩,
  ⟨5277347,5476746⟩,
  ⟨5275810,5475255⟩,
  ⟨5274279,5473770⟩,
  ⟨5272753,5472291⟩,
  ⟨5271234,5470818⟩,
  ⟨5269720,5469350⟩,
  ⟨5268212,5467888⟩,
  ⟨5266710,5466431⟩,
  ⟨5265213,5464980⟩,
  ⟨5263723,5463535⟩,
  ⟨5262238,5462095⟩,
  ⟨5260758,5460661⟩,
  ⟨5259284,5459232⟩,
  ⟨5257816,5457809⟩,
  ⟨5256353,5456390⟩,
  ⟨5254895,5454977⟩,
  ⟨5253443,5453570⟩,
  ⟨5251996,5452167⟩,
  ⟨5250554,5450770⟩
]

theorem screenA433200Block00224_00256 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00224 screenA433200Boundary00256 screenA433200Rows00224_00256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 224 screenA433200Rows00224_00256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows00256_00288 : List CellEndpoint := [
  ⟨5249118,5449378⟩,
  ⟨5247687,5447991⟩,
  ⟨5246261,5446609⟩,
  ⟨5244840,5445232⟩,
  ⟨5243424,5443860⟩,
  ⟨5242014,5442493⟩,
  ⟨5240608,5441131⟩,
  ⟨5239207,5439774⟩,
  ⟨5237811,5438421⟩,
  ⟨5236421,5437074⟩,
  ⟨5235035,5435731⟩,
  ⟨5233654,5434392⟩,
  ⟨5232277,5433059⟩,
  ⟨5230906,5431730⟩,
  ⟨5229539,5430406⟩,
  ⟨5228177,5429087⟩,
  ⟨5226819,5427772⟩,
  ⟨5225467,5426461⟩,
  ⟨5224118,5425155⟩,
  ⟨5222775,5423854⟩,
  ⟨5221436,5422556⟩,
  ⟨5220101,5421264⟩,
  ⟨5218771,5419975⟩,
  ⟨5217445,5418691⟩,
  ⟨5216124,5417412⟩,
  ⟨5214807,5416136⟩,
  ⟨5213495,5414865⟩,
  ⟨5212186,5413598⟩,
  ⟨5210882,5412336⟩,
  ⟨5209583,5411077⟩,
  ⟨5208287,5409823⟩,
  ⟨5206996,5408572⟩
]

theorem screenA433200Block00256_00288 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00256 screenA433200Boundary00288 screenA433200Rows00256_00288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 256 screenA433200Rows00256_00288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows00288_00320 : List CellEndpoint := [
  ⟨5205709,5407326⟩,
  ⟨5204426,5406084⟩,
  ⟨5203147,5404846⟩,
  ⟨5201873,5403611⟩,
  ⟨5200602,5402381⟩,
  ⟨5199336,5401155⟩,
  ⟨5198073,5399933⟩,
  ⟨5196814,5398714⟩,
  ⟨5195560,5397500⟩,
  ⟨5194309,5396289⟩,
  ⟨5193062,5395082⟩,
  ⟨5191820,5393879⟩,
  ⟨5190580,5392679⟩,
  ⟨5189345,5391484⟩,
  ⟨5188114,5390292⟩,
  ⟨5186886,5389104⟩,
  ⟨5185662,5387919⟩,
  ⟨5184442,5386738⟩,
  ⟨5183226,5385561⟩,
  ⟨5182013,5384387⟩,
  ⟨5180804,5383217⟩,
  ⟨5179599,5382050⟩,
  ⟨5178397,5380887⟩,
  ⟨5177199,5379728⟩,
  ⟨5176004,5378572⟩,
  ⟨5174813,5377419⟩,
  ⟨5173626,5376270⟩,
  ⟨5172442,5375125⟩,
  ⟨5171261,5373982⟩,
  ⟨5170084,5372843⟩,
  ⟨5168911,5371708⟩,
  ⟨5167741,5370576⟩
]

theorem screenA433200Block00288_00320 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00288 screenA433200Boundary00320 screenA433200Rows00288_00320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 288 screenA433200Rows00288_00320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows00320_00352 : List CellEndpoint := [
  ⟨5166574,5369447⟩,
  ⟨5165410,5368321⟩,
  ⟨5164250,5367199⟩,
  ⟨5163094,5366080⟩,
  ⟨5161940,5364964⟩,
  ⟨5160790,5363851⟩,
  ⟨5159644,5362742⟩,
  ⟨5158500,5361636⟩,
  ⟨5157360,5360533⟩,
  ⟨5156223,5359433⟩,
  ⟨5155089,5358336⟩,
  ⟨5153958,5357242⟩,
  ⟨5152831,5356152⟩,
  ⟨5151707,5355064⟩,
  ⟨5150585,5353980⟩,
  ⟨5149467,5352899⟩,
  ⟨5148352,5351820⟩,
  ⟨5147240,5350745⟩,
  ⟨5146132,5349672⟩,
  ⟨5145026,5348603⟩,
  ⟨5143923,5347537⟩,
  ⟨5142823,5346473⟩,
  ⟨5141727,5345412⟩,
  ⟨5140633,5344355⟩,
  ⟨5139542,5343300⟩,
  ⟨5138454,5342248⟩,
  ⟨5137369,5341199⟩,
  ⟨5136287,5340152⟩,
  ⟨5135208,5339109⟩,
  ⟨5134132,5338068⟩,
  ⟨5133058,5337030⟩,
  ⟨5131988,5335995⟩
]

theorem screenA433200Block00320_00352 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00320 screenA433200Boundary00352 screenA433200Rows00320_00352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 320 screenA433200Rows00320_00352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows00352_00384 : List CellEndpoint := [
  ⟨5130920,5334963⟩,
  ⟨5129855,5333933⟩,
  ⟨5128793,5332906⟩,
  ⟨5127733,5331882⟩,
  ⟨5126677,5330861⟩,
  ⟨5125623,5329842⟩,
  ⟨5124572,5328826⟩,
  ⟨5123523,5327812⟩,
  ⟨5122478,5326802⟩,
  ⟨5121435,5325793⟩,
  ⟨5120395,5324788⟩,
  ⟨5119357,5323785⟩,
  ⟨5118322,5322784⟩,
  ⟨5117290,5321786⟩,
  ⟨5116260,5320791⟩,
  ⟨5115233,5319798⟩,
  ⟨5114208,5318808⟩,
  ⟨5113186,5317820⟩,
  ⟨5112167,5316835⟩,
  ⟨5111150,5315853⟩,
  ⟨5110136,5314872⟩,
  ⟨5109124,5313895⟩,
  ⟨5108115,5312919⟩,
  ⟨5107108,5311946⟩,
  ⟨5106104,5310976⟩,
  ⟨5105102,5310008⟩,
  ⟨5104103,5309042⟩,
  ⟨5103106,5308079⟩,
  ⟨5102112,5307118⟩,
  ⟨5101120,5306159⟩,
  ⟨5100130,5305203⟩,
  ⟨5099143,5304249⟩
]

theorem screenA433200Block00352_00384 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00352 screenA433200Boundary00384 screenA433200Rows00352_00384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 352 screenA433200Rows00352_00384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows00384_00416 : List CellEndpoint := [
  ⟨5098158,5303298⟩,
  ⟨5097176,5302349⟩,
  ⟨5096196,5301402⟩,
  ⟨5095218,5300457⟩,
  ⟨5094243,5299515⟩,
  ⟨5093270,5298575⟩,
  ⟨5092299,5297637⟩,
  ⟨5091331,5296701⟩,
  ⟨5090365,5295768⟩,
  ⟨5089401,5294837⟩,
  ⟨5088439,5293908⟩,
  ⟨5087480,5292981⟩,
  ⟨5086523,5292057⟩,
  ⟨5085568,5291134⟩,
  ⟨5084616,5290214⟩,
  ⟨5083665,5289296⟩,
  ⟨5082717,5288381⟩,
  ⟨5081771,5287467⟩,
  ⟨5080828,5286555⟩,
  ⟨5079886,5285646⟩,
  ⟨5078947,5284738⟩,
  ⟨5078009,5283833⟩,
  ⟨5077074,5282930⟩,
  ⟨5076141,5282029⟩,
  ⟨5075210,5281130⟩,
  ⟨5074282,5280233⟩,
  ⟨5073355,5279338⟩,
  ⟨5072431,5278445⟩,
  ⟨5071508,5277554⟩,
  ⟨5070588,5276666⟩,
  ⟨5069669,5275779⟩,
  ⟨5068753,5274894⟩
]

theorem screenA433200Block00384_00416 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00384 screenA433200Boundary00416 screenA433200Rows00384_00416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 384 screenA433200Rows00384_00416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows00416_00448 : List CellEndpoint := [
  ⟨5067839,5274011⟩,
  ⟨5066927,5273130⟩,
  ⟨5066017,5272251⟩,
  ⟨5065109,5271374⟩,
  ⟨5064202,5270500⟩,
  ⟨5063298,5269627⟩,
  ⟨5062396,5268755⟩,
  ⟨5061496,5267886⟩,
  ⟨5060598,5267019⟩,
  ⟨5059702,5266154⟩,
  ⟨5058807,5265290⟩,
  ⟨5057915,5264429⟩,
  ⟨5057025,5263569⟩,
  ⟨5056136,5262711⟩,
  ⟨5055250,5261856⟩,
  ⟨5054365,5261001⟩,
  ⟨5053482,5260149⟩,
  ⟨5052602,5259299⟩,
  ⟨5051723,5258450⟩,
  ⟨5050846,5257604⟩,
  ⟨5049970,5256759⟩,
  ⟨5049097,5255916⟩,
  ⟨5048226,5255075⟩,
  ⟨5047356,5254235⟩,
  ⟨5046488,5253397⟩,
  ⟨5045622,5252561⟩,
  ⟨5044758,5251727⟩,
  ⟨5043896,5250895⟩,
  ⟨5043035,5250064⟩,
  ⟨5042176,5249235⟩,
  ⟨5041319,5248408⟩,
  ⟨5040464,5247583⟩
]

theorem screenA433200Block00416_00448 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00416 screenA433200Boundary00448 screenA433200Rows00416_00448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 416 screenA433200Rows00416_00448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows00448_00480 : List CellEndpoint := [
  ⟨5039611,5246759⟩,
  ⟨5038759,5245937⟩,
  ⟨5037909,5245117⟩,
  ⟨5037061,5244298⟩,
  ⟨5036215,5243481⟩,
  ⟨5035370,5242666⟩,
  ⟨5034527,5241853⟩,
  ⟨5033686,5241041⟩,
  ⟨5032846,5240231⟩,
  ⟨5032009,5239422⟩,
  ⟨5031172,5238615⟩,
  ⟨5030338,5237810⟩,
  ⟨5029505,5237007⟩,
  ⟨5028674,5236205⟩,
  ⟨5027845,5235404⟩,
  ⟨5027017,5234606⟩,
  ⟨5026191,5233808⟩,
  ⟨5025367,5233013⟩,
  ⟨5024544,5232219⟩,
  ⟨5023723,5231427⟩,
  ⟨5022903,5230636⟩,
  ⟨5022085,5229847⟩,
  ⟨5021269,5229059⟩,
  ⟨5020454,5228273⟩,
  ⟨5019641,5227489⟩,
  ⟨5018830,5226706⟩,
  ⟨5018020,5225924⟩,
  ⟨5017211,5225145⟩,
  ⟨5016405,5224366⟩,
  ⟨5015600,5223590⟩,
  ⟨5014796,5222814⟩,
  ⟨5013994,5222041⟩
]

theorem screenA433200Block00448_00480 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00448 screenA433200Boundary00480 screenA433200Rows00448_00480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 448 screenA433200Rows00448_00480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows00480_00512 : List CellEndpoint := [
  ⟨5013193,5221268⟩,
  ⟨5012394,5220498⟩,
  ⟨5011597,5219728⟩,
  ⟨5010801,5218961⟩,
  ⟨5010007,5218194⟩,
  ⟨5009214,5217429⟩,
  ⟨5008423,5216666⟩,
  ⟨5007633,5215904⟩,
  ⟨5006844,5215144⟩,
  ⟨5006058,5214385⟩,
  ⟨5005272,5213627⟩,
  ⟨5004488,5212871⟩,
  ⟨5003706,5212117⟩,
  ⟨5002925,5211364⟩,
  ⟨5002146,5210612⟩,
  ⟨5001368,5209861⟩,
  ⟨5000591,5209112⟩,
  ⟨4999816,5208365⟩,
  ⟨4999042,5207619⟩,
  ⟨4998270,5206874⟩,
  ⟨4997499,5206131⟩,
  ⟨4996730,5205389⟩,
  ⟨4995962,5204648⟩,
  ⟨4995196,5203909⟩,
  ⟨4994431,5203171⟩,
  ⟨4993667,5202435⟩,
  ⟨4992905,5201700⟩,
  ⟨4992144,5200966⟩,
  ⟨4991384,5200233⟩,
  ⟨4990626,5199502⟩,
  ⟨4989869,5198773⟩,
  ⟨4989114,5198044⟩
]

theorem screenA433200Block00480_00512 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00480 screenA433200Boundary00512 screenA433200Rows00480_00512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 480 screenA433200Rows00480_00512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows00000_00064 : List CellEndpoint := screenA433200Rows00000_00032++screenA433200Rows00032_00064
theorem screenA433200Block00000_00064 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00000 screenA433200Boundary00064 screenA433200Rows00000_00064 :=
  screenA433200Block00000_00032.append screenA433200Block00032_00064

def screenA433200Rows00064_00128 : List CellEndpoint := screenA433200Rows00064_00096++screenA433200Rows00096_00128
theorem screenA433200Block00064_00128 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00064 screenA433200Boundary00128 screenA433200Rows00064_00128 :=
  screenA433200Block00064_00096.append screenA433200Block00096_00128

def screenA433200Rows00000_00128 : List CellEndpoint := screenA433200Rows00000_00064++screenA433200Rows00064_00128
theorem screenA433200Block00000_00128 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00000 screenA433200Boundary00128 screenA433200Rows00000_00128 :=
  screenA433200Block00000_00064.append screenA433200Block00064_00128

def screenA433200Rows00128_00192 : List CellEndpoint := screenA433200Rows00128_00160++screenA433200Rows00160_00192
theorem screenA433200Block00128_00192 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00128 screenA433200Boundary00192 screenA433200Rows00128_00192 :=
  screenA433200Block00128_00160.append screenA433200Block00160_00192

def screenA433200Rows00192_00256 : List CellEndpoint := screenA433200Rows00192_00224++screenA433200Rows00224_00256
theorem screenA433200Block00192_00256 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00192 screenA433200Boundary00256 screenA433200Rows00192_00256 :=
  screenA433200Block00192_00224.append screenA433200Block00224_00256

def screenA433200Rows00128_00256 : List CellEndpoint := screenA433200Rows00128_00192++screenA433200Rows00192_00256
theorem screenA433200Block00128_00256 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00128 screenA433200Boundary00256 screenA433200Rows00128_00256 :=
  screenA433200Block00128_00192.append screenA433200Block00192_00256

def screenA433200Rows00000_00256 : List CellEndpoint := screenA433200Rows00000_00128++screenA433200Rows00128_00256
theorem screenA433200Block00000_00256 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00000 screenA433200Boundary00256 screenA433200Rows00000_00256 :=
  screenA433200Block00000_00128.append screenA433200Block00128_00256

def screenA433200Rows00256_00320 : List CellEndpoint := screenA433200Rows00256_00288++screenA433200Rows00288_00320
theorem screenA433200Block00256_00320 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00256 screenA433200Boundary00320 screenA433200Rows00256_00320 :=
  screenA433200Block00256_00288.append screenA433200Block00288_00320

def screenA433200Rows00320_00384 : List CellEndpoint := screenA433200Rows00320_00352++screenA433200Rows00352_00384
theorem screenA433200Block00320_00384 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00320 screenA433200Boundary00384 screenA433200Rows00320_00384 :=
  screenA433200Block00320_00352.append screenA433200Block00352_00384

def screenA433200Rows00256_00384 : List CellEndpoint := screenA433200Rows00256_00320++screenA433200Rows00320_00384
theorem screenA433200Block00256_00384 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00256 screenA433200Boundary00384 screenA433200Rows00256_00384 :=
  screenA433200Block00256_00320.append screenA433200Block00320_00384

def screenA433200Rows00384_00448 : List CellEndpoint := screenA433200Rows00384_00416++screenA433200Rows00416_00448
theorem screenA433200Block00384_00448 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00384 screenA433200Boundary00448 screenA433200Rows00384_00448 :=
  screenA433200Block00384_00416.append screenA433200Block00416_00448

def screenA433200Rows00448_00512 : List CellEndpoint := screenA433200Rows00448_00480++screenA433200Rows00480_00512
theorem screenA433200Block00448_00512 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00448 screenA433200Boundary00512 screenA433200Rows00448_00512 :=
  screenA433200Block00448_00480.append screenA433200Block00480_00512

def screenA433200Rows00384_00512 : List CellEndpoint := screenA433200Rows00384_00448++screenA433200Rows00448_00512
theorem screenA433200Block00384_00512 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00384 screenA433200Boundary00512 screenA433200Rows00384_00512 :=
  screenA433200Block00384_00448.append screenA433200Block00448_00512

def screenA433200Rows00256_00512 : List CellEndpoint := screenA433200Rows00256_00384++screenA433200Rows00384_00512
theorem screenA433200Block00256_00512 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00256 screenA433200Boundary00512 screenA433200Rows00256_00512 :=
  screenA433200Block00256_00384.append screenA433200Block00384_00512

def screenA433200Rows00000_00512 : List CellEndpoint := screenA433200Rows00000_00256++screenA433200Rows00256_00512
theorem screenA433200Block00000_00512 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00000 screenA433200Boundary00512 screenA433200Rows00000_00512 :=
  screenA433200Block00000_00256.append screenA433200Block00256_00512

end V8.RealModel.ScreenGrid
