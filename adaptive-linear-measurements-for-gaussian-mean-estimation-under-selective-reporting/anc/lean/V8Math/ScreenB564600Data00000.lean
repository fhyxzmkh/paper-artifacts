import V8Math.ScreenB564600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB564600Rows00000_00032 : List CellEndpoint := [
  ⟨7052846,8000000⟩,
  ⟨6857415,7204097⟩,
  ⟨6740571,7012726⟩,
  ⟨6656476,6898413⟩,
  ⟨6590538,6816188⟩,
  ⟨6536190,6751748⟩,
  ⟨6489899,6698654⟩,
  ⟨6449543,6653447⟩,
  ⟨6413744,6614048⟩,
  ⟨6381559,6579107⟩,
  ⟨6352310,6547700⟩,
  ⟨6325494,6519164⟩,
  ⟨6300730,6493008⟩,
  ⟨6277719,6468858⟩,
  ⟨6256223,6446421⟩,
  ⟨6236052,6425465⟩,
  ⟨6217046,6405803⟩,
  ⟨6199077,6387280⟩,
  ⟨6182033,6369769⟩,
  ⟨6165823,6353163⟩,
  ⟨6150365,6337371⟩,
  ⟨6135593,6322314⟩,
  ⟨6121445,6307925⟩,
  ⟨6107870,6294147⟩,
  ⟨6094823,6280929⟩,
  ⟨6082262,6268225⟩,
  ⟨6070152,6255996⟩,
  ⟨6058460,6244208⟩,
  ⟨6047159,6232828⟩,
  ⟨6036222,6221828⟩,
  ⟨6025625,6211184⟩,
  ⟨6015348,6200872⟩
]

theorem screenB564600Block00000_00032 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00000 screenB564600Boundary00032 screenB564600Rows00000_00032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 0 screenB564600Rows00000_00032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows00032_00064 : List CellEndpoint := [
  ⟨6005371,6190872⟩,
  ⟨5995677,6181165⟩,
  ⟨5986249,6171734⟩,
  ⟨5977074,6162564⟩,
  ⟨5968137,6153639⟩,
  ⟨5959427,6144946⟩,
  ⟨5950931,6136475⟩,
  ⟨5942639,6128212⟩,
  ⟨5934541,6120149⟩,
  ⟨5926628,6112275⟩,
  ⟨5918892,6104582⟩,
  ⟨5911324,6097060⟩,
  ⟨5903917,6089703⟩,
  ⟨5896665,6082503⟩,
  ⟨5889560,6075454⟩,
  ⟨5882598,6068548⟩,
  ⟨5875771,6061781⟩,
  ⟨5869074,6055146⟩,
  ⟨5862504,6048639⟩,
  ⟨5856054,6042254⟩,
  ⟨5849720,6035987⟩,
  ⟨5843499,6029833⟩,
  ⟨5837385,6023788⟩,
  ⟨5831376,6017849⟩,
  ⟨5825467,6012011⟩,
  ⟨5819656,6006271⟩,
  ⟨5813939,6000626⟩,
  ⟨5808312,5995073⟩,
  ⟨5802774,5989608⟩,
  ⟨5797320,5984229⟩,
  ⟨5791949,5978933⟩,
  ⟨5786658,5973717⟩
]

theorem screenB564600Block00032_00064 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00032 screenB564600Boundary00064 screenB564600Rows00032_00064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 32 screenB564600Rows00032_00064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows00064_00096 : List CellEndpoint := [
  ⟨5781445,5968579⟩,
  ⟨5776307,5963517⟩,
  ⟨5771242,5958528⟩,
  ⟨5766248,5953610⟩,
  ⟨5761322,5948761⟩,
  ⟨5756464,5943979⟩,
  ⟨5751671,5939263⟩,
  ⟨5746941,5934610⟩,
  ⟨5742273,5930018⟩,
  ⟨5737665,5925487⟩,
  ⟨5733115,5921014⟩,
  ⟨5728622,5916598⟩,
  ⟨5724185,5912238⟩,
  ⟨5719801,5907931⟩,
  ⟨5715471,5903677⟩,
  ⟨5711191,5899475⟩,
  ⟨5706962,5895322⟩,
  ⟨5702782,5891218⟩,
  ⟨5698650,5887162⟩,
  ⟨5694564,5883153⟩,
  ⟨5690524,5879189⟩,
  ⟨5686529,5875269⟩,
  ⟨5682577,5871393⟩,
  ⟨5678668,5867560⟩,
  ⟨5674801,5863767⟩,
  ⟨5670974,5860016⟩,
  ⟨5667187,5856304⟩,
  ⟨5663439,5852631⟩,
  ⟨5659730,5848995⟩,
  ⟨5656057,5845397⟩,
  ⟨5652422,5841836⟩,
  ⟨5648822,5838310⟩
]

theorem screenB564600Block00064_00096 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00064 screenB564600Boundary00096 screenB564600Rows00064_00096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 64 screenB564600Rows00064_00096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows00096_00128 : List CellEndpoint := [
  ⟨5645258,5834819⟩,
  ⟨5641728,5831362⟩,
  ⟨5638231,5827939⟩,
  ⟨5634768,5824549⟩,
  ⟨5631338,5821191⟩,
  ⟨5627939,5817864⟩,
  ⟨5624571,5814569⟩,
  ⟨5621234,5811303⟩,
  ⟨5617928,5808068⟩,
  ⟨5614650,5804862⟩,
  ⟨5611402,5801685⟩,
  ⟨5608182,5798536⟩,
  ⟨5604990,5795415⟩,
  ⟨5601826,5792320⟩,
  ⟨5598688,5789253⟩,
  ⟨5595578,5786212⟩,
  ⟨5592493,5783196⟩,
  ⟨5589433,5780206⟩,
  ⟨5586399,5777241⟩,
  ⟨5583390,5774300⟩,
  ⟨5580405,5771384⟩,
  ⟨5577443,5768491⟩,
  ⟨5574506,5765621⟩,
  ⟨5571591,5762774⟩,
  ⟨5568700,5759950⟩,
  ⟨5565830,5757147⟩,
  ⟨5562983,5754367⟩,
  ⟨5560157,5751608⟩,
  ⟨5557353,5748870⟩,
  ⟨5554570,5746153⟩,
  ⟨5551807,5743456⟩,
  ⟨5549065,5740780⟩
]

theorem screenB564600Block00096_00128 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00096 screenB564600Boundary00128 screenB564600Rows00096_00128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 96 screenB564600Rows00096_00128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows00128_00160 : List CellEndpoint := [
  ⟨5546343,5738123⟩,
  ⟨5543641,5735486⟩,
  ⟨5540958,5732868⟩,
  ⟨5538294,5730269⟩,
  ⟨5535649,5727689⟩,
  ⟨5533023,5725127⟩,
  ⟨5530416,5722583⟩,
  ⟨5527826,5720057⟩,
  ⟨5525254,5717548⟩,
  ⟨5522700,5715057⟩,
  ⟨5520163,5712583⟩,
  ⟨5517643,5710126⟩,
  ⟨5515140,5707686⟩,
  ⟨5512654,5705262⟩,
  ⟨5510184,5702854⟩,
  ⟨5507731,5700462⟩,
  ⟨5505293,5698086⟩,
  ⟨5502871,5695725⟩,
  ⟨5500464,5693379⟩,
  ⟨5498073,5691049⟩,
  ⟨5495697,5688734⟩,
  ⟨5493336,5686433⟩,
  ⟨5490990,5684147⟩,
  ⟨5488658,5681875⟩,
  ⟨5486341,5679617⟩,
  ⟨5484037,5677374⟩,
  ⟨5481748,5675144⟩,
  ⟨5479473,5672927⟩,
  ⟨5477211,5670724⟩,
  ⟨5474963,5668535⟩,
  ⟨5472728,5666358⟩,
  ⟨5470506,5664195⟩
]

theorem screenB564600Block00128_00160 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00128 screenB564600Boundary00160 screenB564600Rows00128_00160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 128 screenB564600Rows00128_00160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows00160_00192 : List CellEndpoint := [
  ⟨5468297,5662044⟩,
  ⟨5466102,5659906⟩,
  ⟨5463918,5657780⟩,
  ⟨5461748,5655667⟩,
  ⟨5459589,5653566⟩,
  ⟨5457443,5651476⟩,
  ⟨5455309,5649399⟩,
  ⟨5453187,5647334⟩,
  ⟨5451077,5645280⟩,
  ⟨5448979,5643238⟩,
  ⟨5446892,5641207⟩,
  ⟨5444816,5639187⟩,
  ⟨5442752,5637178⟩,
  ⟨5440699,5635181⟩,
  ⟨5438657,5633194⟩,
  ⟨5436626,5631218⟩,
  ⟨5434606,5629252⟩,
  ⟨5432596,5627297⟩,
  ⟨5430597,5625353⟩,
  ⟨5428608,5623418⟩,
  ⟨5426630,5621494⟩,
  ⟨5424662,5619580⟩,
  ⟨5422704,5617676⟩,
  ⟨5420756,5615781⟩,
  ⟨5418818,5613897⟩,
  ⟨5416890,5612022⟩,
  ⟨5414972,5610156⟩,
  ⟨5413063,5608300⟩,
  ⟨5411163,5606453⟩,
  ⟨5409273,5604616⟩,
  ⟨5407392,5602787⟩,
  ⟨5405521,5600968⟩
]

theorem screenB564600Block00160_00192 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00160 screenB564600Boundary00192 screenB564600Rows00160_00192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 160 screenB564600Rows00160_00192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows00192_00224 : List CellEndpoint := [
  ⟨5403659,5599157⟩,
  ⟨5401805,5597356⟩,
  ⟨5399961,5595563⟩,
  ⟨5398125,5593779⟩,
  ⟨5396298,5592003⟩,
  ⟨5394480,5590236⟩,
  ⟨5392671,5588478⟩,
  ⟨5390870,5586728⟩,
  ⟨5389077,5584986⟩,
  ⟨5387293,5583252⟩,
  ⟨5385517,5581526⟩,
  ⟨5383749,5579808⟩,
  ⟨5381989,5578098⟩,
  ⟨5380237,5576397⟩,
  ⟨5378494,5574703⟩,
  ⟨5376758,5573016⟩,
  ⟨5375030,5571337⟩,
  ⟨5373309,5569666⟩,
  ⟨5371597,5568003⟩,
  ⟨5369892,5566346⟩,
  ⟨5368194,5564698⟩,
  ⟨5366504,5563056⟩,
  ⟨5364821,5561422⟩,
  ⟨5363146,5559795⟩,
  ⟨5361477,5558175⟩,
  ⟨5359816,5556562⟩,
  ⟨5358162,5554956⟩,
  ⟨5356516,5553356⟩,
  ⟨5354876,5551764⟩,
  ⟨5353243,5550179⟩,
  ⟨5351617,5548600⟩,
  ⟨5349998,5547028⟩
]

theorem screenB564600Block00192_00224 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00192 screenB564600Boundary00224 screenB564600Rows00192_00224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 192 screenB564600Rows00192_00224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows00224_00256 : List CellEndpoint := [
  ⟨5348385,5545463⟩,
  ⟨5346779,5543904⟩,
  ⟨5345180,5542351⟩,
  ⟨5343588,5540805⟩,
  ⟨5342002,5539266⟩,
  ⟨5340422,5537733⟩,
  ⟨5338849,5536206⟩,
  ⟨5337282,5534685⟩,
  ⟨5335722,5533171⟩,
  ⟨5334168,5531662⟩,
  ⟨5332620,5530160⟩,
  ⟨5331078,5528664⟩,
  ⟨5329542,5527173⟩,
  ⟨5328012,5525689⟩,
  ⟨5326489,5524210⟩,
  ⟨5324971,5522738⟩,
  ⟨5323459,5521271⟩,
  ⟨5321953,5519810⟩,
  ⟨5320453,5518354⟩,
  ⟨5318959,5516904⟩,
  ⟨5317470,5515460⟩,
  ⟨5315987,5514022⟩,
  ⟨5314510,5512588⟩,
  ⟨5313038,5511161⟩,
  ⟨5311572,5509738⟩,
  ⟨5310111,5508321⟩,
  ⟨5308656,5506910⟩,
  ⟨5307206,5505504⟩,
  ⟨5305761,5504103⟩,
  ⟨5304322,5502707⟩,
  ⟨5302888,5501316⟩,
  ⟨5301460,5499931⟩
]

theorem screenB564600Block00224_00256 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00224 screenB564600Boundary00256 screenB564600Rows00224_00256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 224 screenB564600Rows00224_00256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows00256_00288 : List CellEndpoint := [
  ⟨5300036,5498550⟩,
  ⟨5298618,5497175⟩,
  ⟨5297205,5495805⟩,
  ⟨5295797,5494439⟩,
  ⟨5294394,5493079⟩,
  ⟨5292996,5491723⟩,
  ⟨5291603,5490373⟩,
  ⟨5290215,5489027⟩,
  ⟨5288832,5487686⟩,
  ⟨5287454,5486350⟩,
  ⟨5286080,5485018⟩,
  ⟨5284712,5483691⟩,
  ⟨5283348,5482369⟩,
  ⟨5281989,5481052⟩,
  ⟨5280634,5479739⟩,
  ⟨5279285,5478430⟩,
  ⟨5277939,5477127⟩,
  ⟨5276599,5475827⟩,
  ⟨5275263,5474532⟩,
  ⟨5273932,5473242⟩,
  ⟨5272605,5471956⟩,
  ⟨5271282,5470674⟩,
  ⟨5269964,5469397⟩,
  ⟨5268651,5468124⟩,
  ⟨5267341,5466855⟩,
  ⟨5266037,5465590⟩,
  ⟨5264736,5464330⟩,
  ⟨5263440,5463074⟩,
  ⟨5262148,5461822⟩,
  ⟨5260860,5460574⟩,
  ⟨5259576,5459330⟩,
  ⟨5258297,5458091⟩
]

theorem screenB564600Block00256_00288 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00256 screenB564600Boundary00288 screenB564600Rows00256_00288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 256 screenB564600Rows00256_00288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows00288_00320 : List CellEndpoint := [
  ⟨5257022,5456855⟩,
  ⟨5255751,5455624⟩,
  ⟨5254484,5454396⟩,
  ⟨5253221,5453172⟩,
  ⟨5251962,5451953⟩,
  ⟨5250707,5450737⟩,
  ⟨5249456,5449525⟩,
  ⟨5248209,5448317⟩,
  ⟨5246966,5447113⟩,
  ⟨5245726,5445913⟩,
  ⟨5244491,5444716⟩,
  ⟨5243260,5443523⟩,
  ⟨5242032,5442334⟩,
  ⟨5240808,5441149⟩,
  ⟨5239588,5439967⟩,
  ⟨5238372,5438789⟩,
  ⟨5237159,5437615⟩,
  ⟨5235950,5436444⟩,
  ⟨5234745,5435277⟩,
  ⟨5233544,5434113⟩,
  ⟨5232346,5432953⟩,
  ⟨5231152,5431797⟩,
  ⟨5229961,5430644⟩,
  ⟨5228774,5429494⟩,
  ⟨5227590,5428348⟩,
  ⟨5226410,5427205⟩,
  ⟨5225234,5426066⟩,
  ⟨5224061,5424930⟩,
  ⟨5222891,5423798⟩,
  ⟨5221725,5422669⟩,
  ⟨5220562,5421543⟩,
  ⟨5219403,5420421⟩
]

theorem screenB564600Block00288_00320 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00288 screenB564600Boundary00320 screenB564600Rows00288_00320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 288 screenB564600Rows00288_00320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows00320_00352 : List CellEndpoint := [
  ⟨5218247,5419302⟩,
  ⟨5217095,5418186⟩,
  ⟨5215945,5417073⟩,
  ⟨5214799,5415964⟩,
  ⟨5213657,5414858⟩,
  ⟨5212517,5413755⟩,
  ⟨5211381,5412655⟩,
  ⟨5210248,5411559⟩,
  ⟨5209119,5410465⟩,
  ⟨5207992,5409375⟩,
  ⟨5206869,5408288⟩,
  ⟨5205749,5407203⟩,
  ⟨5204632,5406122⟩,
  ⟨5203518,5405044⟩,
  ⟨5202407,5403969⟩,
  ⟨5201300,5402897⟩,
  ⟨5200195,5401828⟩,
  ⟨5199094,5400762⟩,
  ⟨5197995,5399699⟩,
  ⟨5196900,5398639⟩,
  ⟨5195807,5397582⟩,
  ⟨5194718,5396528⟩,
  ⟨5193631,5395476⟩,
  ⟨5192548,5394428⟩,
  ⟨5191467,5393382⟩,
  ⟨5190390,5392339⟩,
  ⟨5189315,5391299⟩,
  ⟨5188243,5390262⟩,
  ⟨5187174,5389228⟩,
  ⟨5186108,5388196⟩,
  ⟨5185044,5387168⟩,
  ⟨5183984,5386142⟩
]

theorem screenB564600Block00320_00352 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00320 screenB564600Boundary00352 screenB564600Rows00320_00352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 320 screenB564600Rows00320_00352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows00352_00384 : List CellEndpoint := [
  ⟨5182926,5385118⟩,
  ⟨5181871,5384098⟩,
  ⟨5180819,5383080⟩,
  ⟨5179770,5382065⟩,
  ⟨5178723,5381052⟩,
  ⟨5177679,5380042⟩,
  ⟨5176638,5379035⟩,
  ⟨5175599,5378030⟩,
  ⟨5174564,5377028⟩,
  ⟨5173530,5376029⟩,
  ⟨5172500,5375032⟩,
  ⟨5171472,5374038⟩,
  ⟨5170447,5373047⟩,
  ⟨5169424,5372057⟩,
  ⟨5168404,5371071⟩,
  ⟨5167387,5370087⟩,
  ⟨5166372,5369105⟩,
  ⟨5165360,5368126⟩,
  ⟨5164350,5367150⟩,
  ⟨5163343,5366176⟩,
  ⟨5162338,5365204⟩,
  ⟨5161336,5364235⟩,
  ⟨5160336,5363268⟩,
  ⟨5159339,5362304⟩,
  ⟨5158344,5361342⟩,
  ⟨5157352,5360383⟩,
  ⟨5156362,5359425⟩,
  ⟨5155375,5358471⟩,
  ⟨5154390,5357518⟩,
  ⟨5153407,5356568⟩,
  ⟨5152427,5355620⟩,
  ⟨5151449,5354675⟩
]

theorem screenB564600Block00352_00384 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00352 screenB564600Boundary00384 screenB564600Rows00352_00384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 352 screenB564600Rows00352_00384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows00384_00416 : List CellEndpoint := [
  ⟨5150474,5353732⟩,
  ⟨5149501,5352791⟩,
  ⟨5148530,5351853⟩,
  ⟨5147562,5350916⟩,
  ⟨5146596,5349982⟩,
  ⟨5145632,5349051⟩,
  ⟨5144671,5348121⟩,
  ⟨5143711,5347194⟩,
  ⟨5142755,5346269⟩,
  ⟨5141800,5345346⟩,
  ⟨5140848,5344425⟩,
  ⟨5139897,5343507⟩,
  ⟨5138950,5342591⟩,
  ⟨5138004,5341677⟩,
  ⟨5137060,5340765⟩,
  ⟨5136119,5339855⟩,
  ⟨5135180,5338947⟩,
  ⟨5134243,5338042⟩,
  ⟨5133309,5337138⟩,
  ⟨5132376,5336237⟩,
  ⟨5131446,5335337⟩,
  ⟨5130517,5334440⟩,
  ⟨5129591,5333545⟩,
  ⟨5128667,5332652⟩,
  ⟨5127745,5331761⟩,
  ⟨5126825,5330872⟩,
  ⟨5125908,5329985⟩,
  ⟨5124992,5329100⟩,
  ⟨5124078,5328217⟩,
  ⟨5123167,5327337⟩,
  ⟨5122257,5326458⟩,
  ⟨5121350,5325581⟩
]

theorem screenB564600Block00384_00416 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00384 screenB564600Boundary00416 screenB564600Rows00384_00416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 384 screenB564600Rows00384_00416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows00416_00448 : List CellEndpoint := [
  ⟨5120445,5324706⟩,
  ⟨5119541,5323833⟩,
  ⟨5118640,5322962⟩,
  ⟨5117740,5322093⟩,
  ⟨5116843,5321226⟩,
  ⟨5115948,5320361⟩,
  ⟨5115054,5319497⟩,
  ⟨5114163,5318636⟩,
  ⟨5113273,5317776⟩,
  ⟨5112385,5316919⟩,
  ⟨5111500,5316063⟩,
  ⟨5110616,5315209⟩,
  ⟨5109734,5314357⟩,
  ⟨5108854,5313507⟩,
  ⟨5107976,5312659⟩,
  ⟨5107100,5311813⟩,
  ⟨5106226,5310968⟩,
  ⟨5105354,5310126⟩,
  ⟨5104483,5309285⟩,
  ⟨5103615,5308446⟩,
  ⟨5102748,5307608⟩,
  ⟨5101883,5306773⟩,
  ⟨5101020,5305939⟩,
  ⟨5100159,5305107⟩,
  ⟨5099300,5304277⟩,
  ⟨5098442,5303449⟩,
  ⟨5097586,5302622⟩,
  ⟨5096732,5301797⟩,
  ⟨5095880,5300974⟩,
  ⟨5095029,5300153⟩,
  ⟨5094181,5299333⟩,
  ⟨5093334,5298515⟩
]

theorem screenB564600Block00416_00448 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00416 screenB564600Boundary00448 screenB564600Rows00416_00448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 416 screenB564600Rows00416_00448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows00448_00480 : List CellEndpoint := [
  ⟨5092489,5297699⟩,
  ⟨5091645,5296884⟩,
  ⟨5090804,5296071⟩,
  ⟨5089964,5295260⟩,
  ⟨5089126,5294451⟩,
  ⟨5088289,5293643⟩,
  ⟨5087454,5292837⟩,
  ⟨5086621,5292032⟩,
  ⟨5085790,5291229⟩,
  ⟨5084960,5290428⟩,
  ⟨5084132,5289629⟩,
  ⟨5083306,5288831⟩,
  ⟨5082481,5288034⟩,
  ⟨5081658,5287240⟩,
  ⟨5080837,5286447⟩,
  ⟨5080018,5285655⟩,
  ⟨5079199,5284865⟩,
  ⟨5078383,5284077⟩,
  ⟨5077568,5283290⟩,
  ⟨5076755,5282505⟩,
  ⟨5075944,5281722⟩,
  ⟨5075134,5280940⟩,
  ⟨5074325,5280159⟩,
  ⟨5073519,5279380⟩,
  ⟨5072714,5278603⟩,
  ⟨5071910,5277827⟩,
  ⟨5071108,5277053⟩,
  ⟨5070308,5276280⟩,
  ⟨5069509,5275509⟩,
  ⟨5068711,5274739⟩,
  ⟨5067916,5273971⟩,
  ⟨5067122,5273204⟩
]

theorem screenB564600Block00448_00480 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00448 screenB564600Boundary00480 screenB564600Rows00448_00480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 448 screenB564600Rows00448_00480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows00480_00512 : List CellEndpoint := [
  ⟨5066329,5272439⟩,
  ⟨5065538,5271675⟩,
  ⟨5064748,5270913⟩,
  ⟨5063960,5270152⟩,
  ⟨5063173,5269393⟩,
  ⟨5062388,5268635⟩,
  ⟨5061605,5267879⟩,
  ⟨5060823,5267124⟩,
  ⟨5060042,5266370⟩,
  ⟨5059263,5265618⟩,
  ⟨5058485,5264868⟩,
  ⟨5057709,5264119⟩,
  ⟨5056935,5263371⟩,
  ⟨5056161,5262625⟩,
  ⟨5055390,5261880⟩,
  ⟨5054619,5261136⟩,
  ⟨5053850,5260394⟩,
  ⟨5053083,5259653⟩,
  ⟨5052317,5258914⟩,
  ⟨5051552,5258176⟩,
  ⟨5050789,5257440⟩,
  ⟨5050027,5256704⟩,
  ⟨5049267,5255971⟩,
  ⟨5048508,5255238⟩,
  ⟨5047750,5254507⟩,
  ⟨5046994,5253777⟩,
  ⟨5046240,5253049⟩,
  ⟨5045486,5252322⟩,
  ⟨5044734,5251596⟩,
  ⟨5043984,5250872⟩,
  ⟨5043234,5250149⟩,
  ⟨5042486,5249427⟩
]

theorem screenB564600Block00480_00512 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00480 screenB564600Boundary00512 screenB564600Rows00480_00512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 480 screenB564600Rows00480_00512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows00512_00544 : List CellEndpoint := [
  ⟨5041740,5248707⟩,
  ⟨5040995,5247988⟩,
  ⟨5040251,5247270⟩,
  ⟨5039508,5246554⟩,
  ⟨5038767,5245838⟩,
  ⟨5038027,5245124⟩,
  ⟨5037289,5244412⟩,
  ⟨5036551,5243701⟩,
  ⟨5035816,5242991⟩,
  ⟨5035081,5242282⟩,
  ⟨5034348,5241574⟩,
  ⟨5033616,5240868⟩,
  ⟨5032885,5240163⟩,
  ⟨5032156,5239460⟩,
  ⟨5031428,5238757⟩,
  ⟨5030701,5238056⟩,
  ⟨5029975,5237356⟩,
  ⟨5029251,5236657⟩,
  ⟨5028528,5235960⟩,
  ⟨5027806,5235263⟩,
  ⟨5027086,5234568⟩,
  ⟨5026367,5233875⟩,
  ⟨5025649,5233182⟩,
  ⟨5024932,5232491⟩,
  ⟨5024216,5231800⟩,
  ⟨5023502,5231111⟩,
  ⟨5022789,5230424⟩,
  ⟨5022077,5229737⟩,
  ⟨5021367,5229052⟩,
  ⟨5020657,5228367⟩,
  ⟨5019949,5227684⟩,
  ⟨5019242,5227003⟩
]

theorem screenB564600Block00512_00544 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00512 screenB564600Boundary00544 screenB564600Rows00512_00544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 512 screenB564600Rows00512_00544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows00544_00576 : List CellEndpoint := [
  ⟨5018537,5226322⟩,
  ⟨5017832,5225642⟩,
  ⟨5017129,5224964⟩,
  ⟨5016427,5224287⟩,
  ⟨5015726,5223611⟩,
  ⟨5015026,5222936⟩,
  ⟨5014327,5222262⟩,
  ⟨5013630,5221589⟩,
  ⟨5012934,5220918⟩,
  ⟨5012239,5220248⟩,
  ⟨5011545,5219578⟩,
  ⟨5010852,5218910⟩,
  ⟨5010161,5218243⟩,
  ⟨5009470,5217578⟩,
  ⟨5008781,5216913⟩,
  ⟨5008093,5216249⟩,
  ⟨5007406,5215587⟩,
  ⟨5006720,5214925⟩,
  ⟨5006035,5214265⟩,
  ⟨5005352,5213606⟩,
  ⟨5004669,5212948⟩,
  ⟨5003988,5212291⟩,
  ⟨5003307,5211635⟩,
  ⟨5002628,5210980⟩,
  ⟨5001950,5210326⟩,
  ⟨5001273,5209673⟩,
  ⟨5000598,5209022⟩,
  ⟨4999923,5208371⟩,
  ⟨4999249,5207722⟩,
  ⟨4998577,5207073⟩,
  ⟨4997905,5206426⟩,
  ⟨4997235,5205779⟩
]

theorem screenB564600Block00544_00576 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00544 screenB564600Boundary00576 screenB564600Rows00544_00576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 544 screenB564600Rows00544_00576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows00576_00608 : List CellEndpoint := [
  ⟨4996566,5205134⟩,
  ⟨4995897,5204490⟩,
  ⟨4995230,5203847⟩,
  ⟨4994564,5203204⟩,
  ⟨4993899,5202563⟩,
  ⟨4993235,5201923⟩,
  ⟨4992572,5201284⟩,
  ⟨4991911,5200646⟩,
  ⟨4991250,5200009⟩,
  ⟨4990590,5199373⟩,
  ⟨4989931,5198738⟩,
  ⟨4989274,5198104⟩,
  ⟨4988617,5197471⟩,
  ⟨4987962,5196839⟩,
  ⟨4987307,5196208⟩,
  ⟨4986654,5195578⟩,
  ⟨4986001,5194949⟩,
  ⟨4985350,5194321⟩,
  ⟨4984699,5193694⟩,
  ⟨4984050,5193068⟩,
  ⟨4983401,5192443⟩,
  ⟨4982754,5191819⟩,
  ⟨4982107,5191196⟩,
  ⟨4981462,5190574⟩,
  ⟨4980818,5189952⟩,
  ⟨4980174,5189332⟩,
  ⟨4979532,5188713⟩,
  ⟨4978890,5188095⟩,
  ⟨4978250,5187477⟩,
  ⟨4977610,5186861⟩,
  ⟨4976972,5186246⟩,
  ⟨4976334,5185631⟩
]

theorem screenB564600Block00576_00608 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00576 screenB564600Boundary00608 screenB564600Rows00576_00608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 576 screenB564600Rows00576_00608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows00608_00640 : List CellEndpoint := [
  ⟨4975698,5185018⟩,
  ⟨4975062,5184405⟩,
  ⟨4974427,5183793⟩,
  ⟨4973794,5183183⟩,
  ⟨4973161,5182573⟩,
  ⟨4972529,5181964⟩,
  ⟨4971899,5181356⟩,
  ⟨4971269,5180749⟩,
  ⟨4970640,5180143⟩,
  ⟨4970012,5179538⟩,
  ⟨4969385,5178933⟩,
  ⟨4968759,5178330⟩,
  ⟨4968134,5177728⟩,
  ⟨4967509,5177126⟩,
  ⟨4966886,5176526⟩,
  ⟨4966264,5175926⟩,
  ⟨4965642,5175327⟩,
  ⟨4965022,5174729⟩,
  ⟨4964402,5174132⟩,
  ⟨4963784,5173536⟩,
  ⟨4963166,5172941⟩,
  ⟨4962549,5172346⟩,
  ⟨4961933,5171753⟩,
  ⟨4961318,5171160⟩,
  ⟨4960704,5170568⟩,
  ⟨4960091,5169977⟩,
  ⟨4959478,5169387⟩,
  ⟨4958867,5168798⟩,
  ⟨4958256,5168210⟩,
  ⟨4957647,5167622⟩,
  ⟨4957038,5167036⟩,
  ⟨4956430,5166450⟩
]

theorem screenB564600Block00608_00640 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00608 screenB564600Boundary00640 screenB564600Rows00608_00640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 608 screenB564600Rows00608_00640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows00640_00672 : List CellEndpoint := [
  ⟨4955823,5165865⟩,
  ⟨4955217,5165281⟩,
  ⟨4954612,5164698⟩,
  ⟨4954007,5164116⟩,
  ⟨4953404,5163534⟩,
  ⟨4952801,5162954⟩,
  ⟨4952199,5162374⟩,
  ⟨4951598,5161795⟩,
  ⟨4950998,5161217⟩,
  ⟨4950399,5160640⟩,
  ⟨4949801,5160063⟩,
  ⟨4949203,5159488⟩,
  ⟨4948606,5158913⟩,
  ⟨4948011,5158339⟩,
  ⟨4947416,5157766⟩,
  ⟨4946821,5157193⟩,
  ⟨4946228,5156622⟩,
  ⟨4945636,5156051⟩,
  ⟨4945044,5155481⟩,
  ⟨4944453,5154912⟩,
  ⟨4943863,5154344⟩,
  ⟨4943274,5153776⟩,
  ⟨4942686,5153209⟩,
  ⟨4942098,5152643⟩,
  ⟨4941512,5152078⟩,
  ⟨4940926,5151514⟩,
  ⟨4940341,5150951⟩,
  ⟨4939757,5150388⟩,
  ⟨4939173,5149826⟩,
  ⟨4938590,5149265⟩,
  ⟨4938009,5148704⟩,
  ⟨4937428,5148145⟩
]

theorem screenB564600Block00640_00672 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00640 screenB564600Boundary00672 screenB564600Rows00640_00672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 640 screenB564600Rows00640_00672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows00672_00704 : List CellEndpoint := [
  ⟨4936847,5147586⟩,
  ⟨4936268,5147028⟩,
  ⟨4935689,5146470⟩,
  ⟨4935112,5145914⟩,
  ⟨4934535,5145358⟩,
  ⟨4933958,5144803⟩,
  ⟨4933383,5144249⟩,
  ⟨4932808,5143695⟩,
  ⟨4932234,5143143⟩,
  ⟨4931661,5142591⟩,
  ⟨4931089,5142040⟩,
  ⟨4930517,5141489⟩,
  ⟨4929947,5140939⟩,
  ⟨4929377,5140391⟩,
  ⟨4928807,5139842⟩,
  ⟨4928239,5139295⟩,
  ⟨4927671,5138748⟩,
  ⟨4927104,5138202⟩,
  ⟨4926538,5137657⟩,
  ⟨4925973,5137112⟩,
  ⟨4925408,5136569⟩,
  ⟨4924844,5136026⟩,
  ⟨4924281,5135483⟩,
  ⟨4923718,5134942⟩,
  ⟨4923157,5134401⟩,
  ⟨4922596,5133861⟩,
  ⟨4922036,5133321⟩,
  ⟨4921476,5132783⟩,
  ⟨4920918,5132245⟩,
  ⟨4920360,5131708⟩,
  ⟨4919802,5131171⟩,
  ⟨4919246,5130635⟩
]

theorem screenB564600Block00672_00704 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00672 screenB564600Boundary00704 screenB564600Rows00672_00704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 672 screenB564600Rows00672_00704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows00704_00736 : List CellEndpoint := [
  ⟨4918690,5130100⟩,
  ⟨4918135,5129566⟩,
  ⟨4917581,5129032⟩,
  ⟨4917027,5128499⟩,
  ⟨4916474,5127967⟩,
  ⟨4915922,5127435⟩,
  ⟨4915371,5126904⟩,
  ⟨4914820,5126374⟩,
  ⟨4914270,5125844⟩,
  ⟨4913721,5125316⟩,
  ⟨4913172,5124787⟩,
  ⟨4912625,5124260⟩,
  ⟨4912077,5123733⟩,
  ⟨4911531,5123207⟩,
  ⟨4910985,5122682⟩,
  ⟨4910440,5122157⟩,
  ⟨4909896,5121633⟩,
  ⟨4909352,5121110⟩,
  ⟨4908809,5120587⟩,
  ⟨4908267,5120065⟩,
  ⟨4907726,5119544⟩,
  ⟨4907185,5119023⟩,
  ⟨4906645,5118503⟩,
  ⟨4906105,5117984⟩,
  ⟨4905566,5117465⟩,
  ⟨4905028,5116947⟩,
  ⟨4904491,5116430⟩,
  ⟨4903954,5115913⟩,
  ⟨4903418,5115397⟩,
  ⟨4902883,5114882⟩,
  ⟨4902348,5114367⟩,
  ⟨4901814,5113853⟩
]

theorem screenB564600Block00704_00736 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00704 screenB564600Boundary00736 screenB564600Rows00704_00736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 704 screenB564600Rows00704_00736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows00736_00768 : List CellEndpoint := [
  ⟨4901280,5113339⟩,
  ⟨4900748,5112827⟩,
  ⟨4900216,5112315⟩,
  ⟨4899684,5111803⟩,
  ⟨4899154,5111292⟩,
  ⟨4898624,5110782⟩,
  ⟨4898094,5110273⟩,
  ⟨4897566,5109764⟩,
  ⟨4897037,5109255⟩,
  ⟨4896510,5108748⟩,
  ⟨4895983,5108241⟩,
  ⟨4895457,5107734⟩,
  ⟨4894932,5107229⟩,
  ⟨4894407,5106724⟩,
  ⟨4893883,5106219⟩,
  ⟨4893359,5105715⟩,
  ⟨4892836,5105212⟩,
  ⟨4892314,5104709⟩,
  ⟨4891793,5104207⟩,
  ⟨4891272,5103706⟩,
  ⟨4890751,5103205⟩,
  ⟨4890232,5102705⟩,
  ⟨4889713,5102206⟩,
  ⟨4889194,5101707⟩,
  ⟨4888677,5101209⟩,
  ⟨4888159,5100711⟩,
  ⟨4887643,5100214⟩,
  ⟨4887127,5099717⟩,
  ⟨4886612,5099221⟩,
  ⟨4886097,5098726⟩,
  ⟨4885583,5098232⟩,
  ⟨4885070,5097737⟩
]

theorem screenB564600Block00736_00768 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00736 screenB564600Boundary00768 screenB564600Rows00736_00768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 736 screenB564600Rows00736_00768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows00768_00800 : List CellEndpoint := [
  ⟨4884557,5097244⟩,
  ⟨4884045,5096751⟩,
  ⟨4883533,5096259⟩,
  ⟨4883022,5095767⟩,
  ⟨4882512,5095276⟩,
  ⟨4882002,5094786⟩,
  ⟨4881493,5094296⟩,
  ⟨4880984,5093806⟩,
  ⟨4880477,5093318⟩,
  ⟨4879969,5092830⟩,
  ⟨4879463,5092342⟩,
  ⟨4878957,5091855⟩,
  ⟨4878451,5091369⟩,
  ⟨4877946,5090883⟩,
  ⟨4877442,5090398⟩,
  ⟨4876938,5089913⟩,
  ⟨4876435,5089429⟩,
  ⟨4875933,5088946⟩,
  ⟨4875431,5088463⟩,
  ⟨4874929,5087980⟩,
  ⟨4874429,5087498⟩,
  ⟨4873928,5087017⟩,
  ⟨4873429,5086537⟩,
  ⟨4872930,5086056⟩,
  ⟨4872431,5085577⟩,
  ⟨4871934,5085098⟩,
  ⟨4871436,5084620⟩,
  ⟨4870940,5084142⟩,
  ⟨4870444,5083665⟩,
  ⟨4869948,5083188⟩,
  ⟨4869453,5082712⟩,
  ⟨4868959,5082236⟩
]

theorem screenB564600Block00768_00800 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00768 screenB564600Boundary00800 screenB564600Rows00768_00800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 768 screenB564600Rows00768_00800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows00800_00832 : List CellEndpoint := [
  ⟨4868465,5081761⟩,
  ⟨4867972,5081286⟩,
  ⟨4867479,5080813⟩,
  ⟨4866987,5080339⟩,
  ⟨4866495,5079866⟩,
  ⟨4866004,5079394⟩,
  ⟨4865514,5078922⟩,
  ⟨4865024,5078451⟩,
  ⟨4864535,5077980⟩,
  ⟨4864046,5077510⟩,
  ⟨4863558,5077041⟩,
  ⟨4863070,5076572⟩,
  ⟨4862583,5076103⟩,
  ⟨4862097,5075635⟩,
  ⟨4861611,5075168⟩,
  ⟨4861125,5074701⟩,
  ⟨4860641,5074234⟩,
  ⟨4860156,5073768⟩,
  ⟨4859673,5073303⟩,
  ⟨4859189,5072838⟩,
  ⟨4858707,5072374⟩,
  ⟨4858225,5071910⟩,
  ⟨4857743,5071447⟩,
  ⟨4857262,5070984⟩,
  ⟨4856781,5070522⟩,
  ⟨4856302,5070061⟩,
  ⟨4855822,5069600⟩,
  ⟨4855343,5069139⟩,
  ⟨4854865,5068679⟩,
  ⟨4854387,5068219⟩,
  ⟨4853910,5067760⟩,
  ⟨4853433,5067302⟩
]

theorem screenB564600Block00800_00832 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00800 screenB564600Boundary00832 screenB564600Rows00800_00832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 800 screenB564600Rows00800_00832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows00832_00864 : List CellEndpoint := [
  ⟨4852957,5066844⟩,
  ⟨4852481,5066386⟩,
  ⟨4852006,5065929⟩,
  ⟨4851531,5065473⟩,
  ⟨4851057,5065017⟩,
  ⟨4850583,5064561⟩,
  ⟨4850110,5064106⟩,
  ⟨4849638,5063652⟩,
  ⟨4849166,5063198⟩,
  ⟨4848694,5062744⟩,
  ⟨4848223,5062291⟩,
  ⟨4847753,5061839⟩,
  ⟨4847283,5061387⟩,
  ⟨4846813,5060935⟩,
  ⟨4846344,5060484⟩,
  ⟨4845876,5060034⟩,
  ⟨4845408,5059584⟩,
  ⟨4844941,5059134⟩,
  ⟨4844474,5058685⟩,
  ⟨4844007,5058237⟩,
  ⟨4843541,5057789⟩,
  ⟨4843076,5057341⟩,
  ⟨4842611,5056894⟩,
  ⟨4842147,5056448⟩,
  ⟨4841683,5056002⟩,
  ⟨4841219,5055556⟩,
  ⟨4840757,5055111⟩,
  ⟨4840294,5054666⟩,
  ⟨4839832,5054222⟩,
  ⟨4839371,5053779⟩,
  ⟨4838910,5053335⟩,
  ⟨4838450,5052893⟩
]

theorem screenB564600Block00832_00864 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00832 screenB564600Boundary00864 screenB564600Rows00832_00864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 832 screenB564600Rows00832_00864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows00864_00896 : List CellEndpoint := [
  ⟨4837990,5052451⟩,
  ⟨4837530,5052009⟩,
  ⟨4837071,5051567⟩,
  ⟨4836613,5051127⟩,
  ⟨4836155,5050686⟩,
  ⟨4835697,5050246⟩,
  ⟨4835240,5049807⟩,
  ⟨4834784,5049368⟩,
  ⟨4834328,5048930⟩,
  ⟨4833872,5048492⟩,
  ⟨4833417,5048054⟩,
  ⟨4832963,5047617⟩,
  ⟨4832509,5047181⟩,
  ⟨4832055,5046744⟩,
  ⟨4831602,5046309⟩,
  ⟨4831149,5045874⟩,
  ⟨4830697,5045439⟩,
  ⟨4830245,5045005⟩,
  ⟨4829794,5044571⟩,
  ⟨4829343,5044137⟩,
  ⟨4828893,5043704⟩,
  ⟨4828443,5043272⟩,
  ⟨4827994,5042840⟩,
  ⟨4827545,5042408⟩,
  ⟨4827096,5041977⟩,
  ⟨4826648,5041547⟩,
  ⟨4826201,5041116⟩,
  ⟨4825754,5040687⟩,
  ⟨4825307,5040257⟩,
  ⟨4824861,5039828⟩,
  ⟨4824415,5039400⟩,
  ⟨4823970,5038972⟩
]

theorem screenB564600Block00864_00896 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00864 screenB564600Boundary00896 screenB564600Rows00864_00896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 864 screenB564600Rows00864_00896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows00896_00928 : List CellEndpoint := [
  ⟨4823526,5038545⟩,
  ⟨4823081,5038118⟩,
  ⟨4822637,5037691⟩,
  ⟨4822194,5037265⟩,
  ⟨4821751,5036839⟩,
  ⟨4821309,5036414⟩,
  ⟨4820867,5035989⟩,
  ⟨4820425,5035564⟩,
  ⟨4819984,5035140⟩,
  ⟨4819543,5034717⟩,
  ⟨4819103,5034294⟩,
  ⟨4818663,5033871⟩,
  ⟨4818224,5033449⟩,
  ⟨4817785,5033027⟩,
  ⟨4817347,5032605⟩,
  ⟨4816909,5032184⟩,
  ⟨4816471,5031764⟩,
  ⟨4816034,5031344⟩,
  ⟨4815598,5030924⟩,
  ⟨4815161,5030505⟩,
  ⟨4814726,5030086⟩,
  ⟨4814290,5029667⟩,
  ⟨4813855,5029249⟩,
  ⟨4813421,5028832⟩,
  ⟨4812987,5028415⟩,
  ⟨4812553,5027998⟩,
  ⟨4812120,5027582⟩,
  ⟨4811687,5027166⟩,
  ⟨4811255,5026750⟩,
  ⟨4810823,5026335⟩,
  ⟨4810392,5025921⟩,
  ⟨4809961,5025506⟩
]

theorem screenB564600Block00896_00928 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00896 screenB564600Boundary00928 screenB564600Rows00896_00928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 896 screenB564600Rows00896_00928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows00928_00960 : List CellEndpoint := [
  ⟨4809530,5025093⟩,
  ⟨4809100,5024679⟩,
  ⟨4808670,5024266⟩,
  ⟨4808241,5023854⟩,
  ⟨4807812,5023442⟩,
  ⟨4807384,5023030⟩,
  ⟨4806956,5022618⟩,
  ⟨4806528,5022208⟩,
  ⟨4806101,5021797⟩,
  ⟨4805674,5021387⟩,
  ⟨4805248,5020977⟩,
  ⟨4804822,5020568⟩,
  ⟨4804396,5020159⟩,
  ⟨4803971,5019751⟩,
  ⟨4803547,5019342⟩,
  ⟨4803122,5018935⟩,
  ⟨4802699,5018527⟩,
  ⟨4802275,5018121⟩,
  ⟨4801852,5017714⟩,
  ⟨4801430,5017308⟩,
  ⟨4801007,5016902⟩,
  ⟨4800586,5016497⟩,
  ⟨4800164,5016092⟩,
  ⟨4799743,5015688⟩,
  ⟨4799323,5015284⟩,
  ⟨4798903,5014880⟩,
  ⟨4798483,5014476⟩,
  ⟨4798063,5014074⟩,
  ⟨4797645,5013671⟩,
  ⟨4797226,5013269⟩,
  ⟨4796808,5012867⟩,
  ⟨4796390,5012466⟩
]

theorem screenB564600Block00928_00960 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00928 screenB564600Boundary00960 screenB564600Rows00928_00960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 928 screenB564600Rows00928_00960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows00960_00992 : List CellEndpoint := [
  ⟨4795973,5012065⟩,
  ⟨4795556,5011664⟩,
  ⟨4795139,5011264⟩,
  ⟨4794723,5010864⟩,
  ⟨4794308,5010465⟩,
  ⟨4793892,5010066⟩,
  ⟨4793477,5009667⟩,
  ⟨4793063,5009269⟩,
  ⟨4792649,5008871⟩,
  ⟨4792235,5008473⟩,
  ⟨4791822,5008076⟩,
  ⟨4791409,5007679⟩,
  ⟨4790996,5007283⟩,
  ⟨4790584,5006887⟩,
  ⟨4790172,5006491⟩,
  ⟨4789761,5006096⟩,
  ⟨4789350,5005701⟩,
  ⟨4788939,5005307⟩,
  ⟨4788529,5004913⟩,
  ⟨4788119,5004519⟩,
  ⟨4787710,5004126⟩,
  ⟨4787300,5003733⟩,
  ⟨4786892,5003340⟩,
  ⟨4786483,5002948⟩,
  ⟨4786076,5002556⟩,
  ⟨4785668,5002164⟩,
  ⟨4785261,5001773⟩,
  ⟨4784854,5001382⟩,
  ⟨4784448,5000992⟩,
  ⟨4784042,5000602⟩,
  ⟨4783636,5000212⟩,
  ⟨4783231,4999823⟩
]

theorem screenB564600Block00960_00992 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00960 screenB564600Boundary00992 screenB564600Rows00960_00992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 960 screenB564600Rows00960_00992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows00992_01024 : List CellEndpoint := [
  ⟨4782826,4999434⟩,
  ⟨4782421,4999045⟩,
  ⟨4782017,4998657⟩,
  ⟨4781613,4998269⟩,
  ⟨4781210,4997882⟩,
  ⟨4780807,4997495⟩,
  ⟨4780404,4997108⟩,
  ⟨4780002,4996722⟩,
  ⟨4779600,4996335⟩,
  ⟨4779199,4995950⟩,
  ⟨4778797,4995564⟩,
  ⟨4778397,4995179⟩,
  ⟨4777996,4994795⟩,
  ⟨4777596,4994411⟩,
  ⟨4777196,4994027⟩,
  ⟨4776797,4993643⟩,
  ⟨4776398,4993260⟩,
  ⟨4775999,4992877⟩,
  ⟨4775601,4992494⟩,
  ⟨4775203,4992112⟩,
  ⟨4774806,4991731⟩,
  ⟨4774409,4991349⟩,
  ⟨4774012,4990968⟩,
  ⟨4773615,4990587⟩,
  ⟨4773219,4990207⟩,
  ⟨4772824,4989827⟩,
  ⟨4772428,4989447⟩,
  ⟨4772033,4989068⟩,
  ⟨4771639,4988689⟩,
  ⟨4771244,4988310⟩,
  ⟨4770850,4987932⟩,
  ⟨4770457,4987554⟩
]

theorem screenB564600Block00992_01024 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00992 screenB564600Boundary01024 screenB564600Rows00992_01024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 992 screenB564600Rows00992_01024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows00000_00064 : List CellEndpoint := screenB564600Rows00000_00032++screenB564600Rows00032_00064
theorem screenB564600Block00000_00064 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00000 screenB564600Boundary00064 screenB564600Rows00000_00064 :=
  screenB564600Block00000_00032.append screenB564600Block00032_00064

def screenB564600Rows00064_00128 : List CellEndpoint := screenB564600Rows00064_00096++screenB564600Rows00096_00128
theorem screenB564600Block00064_00128 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00064 screenB564600Boundary00128 screenB564600Rows00064_00128 :=
  screenB564600Block00064_00096.append screenB564600Block00096_00128

def screenB564600Rows00000_00128 : List CellEndpoint := screenB564600Rows00000_00064++screenB564600Rows00064_00128
theorem screenB564600Block00000_00128 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00000 screenB564600Boundary00128 screenB564600Rows00000_00128 :=
  screenB564600Block00000_00064.append screenB564600Block00064_00128

def screenB564600Rows00128_00192 : List CellEndpoint := screenB564600Rows00128_00160++screenB564600Rows00160_00192
theorem screenB564600Block00128_00192 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00128 screenB564600Boundary00192 screenB564600Rows00128_00192 :=
  screenB564600Block00128_00160.append screenB564600Block00160_00192

def screenB564600Rows00192_00256 : List CellEndpoint := screenB564600Rows00192_00224++screenB564600Rows00224_00256
theorem screenB564600Block00192_00256 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00192 screenB564600Boundary00256 screenB564600Rows00192_00256 :=
  screenB564600Block00192_00224.append screenB564600Block00224_00256

def screenB564600Rows00128_00256 : List CellEndpoint := screenB564600Rows00128_00192++screenB564600Rows00192_00256
theorem screenB564600Block00128_00256 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00128 screenB564600Boundary00256 screenB564600Rows00128_00256 :=
  screenB564600Block00128_00192.append screenB564600Block00192_00256

def screenB564600Rows00000_00256 : List CellEndpoint := screenB564600Rows00000_00128++screenB564600Rows00128_00256
theorem screenB564600Block00000_00256 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00000 screenB564600Boundary00256 screenB564600Rows00000_00256 :=
  screenB564600Block00000_00128.append screenB564600Block00128_00256

def screenB564600Rows00256_00320 : List CellEndpoint := screenB564600Rows00256_00288++screenB564600Rows00288_00320
theorem screenB564600Block00256_00320 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00256 screenB564600Boundary00320 screenB564600Rows00256_00320 :=
  screenB564600Block00256_00288.append screenB564600Block00288_00320

def screenB564600Rows00320_00384 : List CellEndpoint := screenB564600Rows00320_00352++screenB564600Rows00352_00384
theorem screenB564600Block00320_00384 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00320 screenB564600Boundary00384 screenB564600Rows00320_00384 :=
  screenB564600Block00320_00352.append screenB564600Block00352_00384

def screenB564600Rows00256_00384 : List CellEndpoint := screenB564600Rows00256_00320++screenB564600Rows00320_00384
theorem screenB564600Block00256_00384 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00256 screenB564600Boundary00384 screenB564600Rows00256_00384 :=
  screenB564600Block00256_00320.append screenB564600Block00320_00384

def screenB564600Rows00384_00448 : List CellEndpoint := screenB564600Rows00384_00416++screenB564600Rows00416_00448
theorem screenB564600Block00384_00448 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00384 screenB564600Boundary00448 screenB564600Rows00384_00448 :=
  screenB564600Block00384_00416.append screenB564600Block00416_00448

def screenB564600Rows00448_00512 : List CellEndpoint := screenB564600Rows00448_00480++screenB564600Rows00480_00512
theorem screenB564600Block00448_00512 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00448 screenB564600Boundary00512 screenB564600Rows00448_00512 :=
  screenB564600Block00448_00480.append screenB564600Block00480_00512

def screenB564600Rows00384_00512 : List CellEndpoint := screenB564600Rows00384_00448++screenB564600Rows00448_00512
theorem screenB564600Block00384_00512 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00384 screenB564600Boundary00512 screenB564600Rows00384_00512 :=
  screenB564600Block00384_00448.append screenB564600Block00448_00512

def screenB564600Rows00256_00512 : List CellEndpoint := screenB564600Rows00256_00384++screenB564600Rows00384_00512
theorem screenB564600Block00256_00512 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00256 screenB564600Boundary00512 screenB564600Rows00256_00512 :=
  screenB564600Block00256_00384.append screenB564600Block00384_00512

def screenB564600Rows00000_00512 : List CellEndpoint := screenB564600Rows00000_00256++screenB564600Rows00256_00512
theorem screenB564600Block00000_00512 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00000 screenB564600Boundary00512 screenB564600Rows00000_00512 :=
  screenB564600Block00000_00256.append screenB564600Block00256_00512

def screenB564600Rows00512_00576 : List CellEndpoint := screenB564600Rows00512_00544++screenB564600Rows00544_00576
theorem screenB564600Block00512_00576 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00512 screenB564600Boundary00576 screenB564600Rows00512_00576 :=
  screenB564600Block00512_00544.append screenB564600Block00544_00576

def screenB564600Rows00576_00640 : List CellEndpoint := screenB564600Rows00576_00608++screenB564600Rows00608_00640
theorem screenB564600Block00576_00640 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00576 screenB564600Boundary00640 screenB564600Rows00576_00640 :=
  screenB564600Block00576_00608.append screenB564600Block00608_00640

def screenB564600Rows00512_00640 : List CellEndpoint := screenB564600Rows00512_00576++screenB564600Rows00576_00640
theorem screenB564600Block00512_00640 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00512 screenB564600Boundary00640 screenB564600Rows00512_00640 :=
  screenB564600Block00512_00576.append screenB564600Block00576_00640

def screenB564600Rows00640_00704 : List CellEndpoint := screenB564600Rows00640_00672++screenB564600Rows00672_00704
theorem screenB564600Block00640_00704 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00640 screenB564600Boundary00704 screenB564600Rows00640_00704 :=
  screenB564600Block00640_00672.append screenB564600Block00672_00704

def screenB564600Rows00704_00768 : List CellEndpoint := screenB564600Rows00704_00736++screenB564600Rows00736_00768
theorem screenB564600Block00704_00768 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00704 screenB564600Boundary00768 screenB564600Rows00704_00768 :=
  screenB564600Block00704_00736.append screenB564600Block00736_00768

def screenB564600Rows00640_00768 : List CellEndpoint := screenB564600Rows00640_00704++screenB564600Rows00704_00768
theorem screenB564600Block00640_00768 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00640 screenB564600Boundary00768 screenB564600Rows00640_00768 :=
  screenB564600Block00640_00704.append screenB564600Block00704_00768

def screenB564600Rows00512_00768 : List CellEndpoint := screenB564600Rows00512_00640++screenB564600Rows00640_00768
theorem screenB564600Block00512_00768 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00512 screenB564600Boundary00768 screenB564600Rows00512_00768 :=
  screenB564600Block00512_00640.append screenB564600Block00640_00768

def screenB564600Rows00768_00832 : List CellEndpoint := screenB564600Rows00768_00800++screenB564600Rows00800_00832
theorem screenB564600Block00768_00832 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00768 screenB564600Boundary00832 screenB564600Rows00768_00832 :=
  screenB564600Block00768_00800.append screenB564600Block00800_00832

def screenB564600Rows00832_00896 : List CellEndpoint := screenB564600Rows00832_00864++screenB564600Rows00864_00896
theorem screenB564600Block00832_00896 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00832 screenB564600Boundary00896 screenB564600Rows00832_00896 :=
  screenB564600Block00832_00864.append screenB564600Block00864_00896

def screenB564600Rows00768_00896 : List CellEndpoint := screenB564600Rows00768_00832++screenB564600Rows00832_00896
theorem screenB564600Block00768_00896 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00768 screenB564600Boundary00896 screenB564600Rows00768_00896 :=
  screenB564600Block00768_00832.append screenB564600Block00832_00896

def screenB564600Rows00896_00960 : List CellEndpoint := screenB564600Rows00896_00928++screenB564600Rows00928_00960
theorem screenB564600Block00896_00960 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00896 screenB564600Boundary00960 screenB564600Rows00896_00960 :=
  screenB564600Block00896_00928.append screenB564600Block00928_00960

def screenB564600Rows00960_01024 : List CellEndpoint := screenB564600Rows00960_00992++screenB564600Rows00992_01024
theorem screenB564600Block00960_01024 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00960 screenB564600Boundary01024 screenB564600Rows00960_01024 :=
  screenB564600Block00960_00992.append screenB564600Block00992_01024

def screenB564600Rows00896_01024 : List CellEndpoint := screenB564600Rows00896_00960++screenB564600Rows00960_01024
theorem screenB564600Block00896_01024 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00896 screenB564600Boundary01024 screenB564600Rows00896_01024 :=
  screenB564600Block00896_00960.append screenB564600Block00960_01024

def screenB564600Rows00768_01024 : List CellEndpoint := screenB564600Rows00768_00896++screenB564600Rows00896_01024
theorem screenB564600Block00768_01024 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00768 screenB564600Boundary01024 screenB564600Rows00768_01024 :=
  screenB564600Block00768_00896.append screenB564600Block00896_01024

def screenB564600Rows00512_01024 : List CellEndpoint := screenB564600Rows00512_00768++screenB564600Rows00768_01024
theorem screenB564600Block00512_01024 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00512 screenB564600Boundary01024 screenB564600Rows00512_01024 :=
  screenB564600Block00512_00768.append screenB564600Block00768_01024

def screenB564600Rows00000_01024 : List CellEndpoint := screenB564600Rows00000_00512++screenB564600Rows00512_01024
theorem screenB564600Block00000_01024 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00000 screenB564600Boundary01024 screenB564600Rows00000_01024 :=
  screenB564600Block00000_00512.append screenB564600Block00512_01024

end V8.RealModel.ScreenGrid
