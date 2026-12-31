import V8Math.ScreenA322300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA322300Rows00000_00032 : List CellEndpoint := [
  ⟨6969711,8000000⟩,
  ⟨6771974,7122664⟩,
  ⟨6653691,6929127⟩,
  ⟨6568529,6813466⟩,
  ⟨6501737,6730245⟩,
  ⟨6446672,6665007⟩,
  ⟨6399761,6611245⟩,
  ⟨6358858,6565462⟩,
  ⟨6322569,6525553⟩,
  ⟨6289939,6490156⟩,
  ⟨6260280,6458335⟩,
  ⟨6233087,6429420⟩,
  ⟨6207971,6402913⟩,
  ⟨6184631,6378436⟩,
  ⟨6162826,6355694⟩,
  ⟨6142362,6334451⟩,
  ⟨6123079,6314518⟩,
  ⟨6104846,6295739⟩,
  ⟨6087551,6277984⟩,
  ⟨6071101,6261146⟩,
  ⟨6055413,6245131⟩,
  ⟨6040419,6229861⟩,
  ⟨6026059,6215269⟩,
  ⟨6012279,6201295⟩,
  ⟨5999034,6187887⟩,
  ⟨5986282,6175001⟩,
  ⟨5973987,6162595⟩,
  ⟨5962116,6150636⟩,
  ⟨5950641,6139091⟩,
  ⟨5939535,6127931⟩,
  ⟨5928774,6117131⟩,
  ⟨5918337,6106668⟩
]

theorem screenA322300Block00000_00032 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00000 screenA322300Boundary00032 screenA322300Rows00000_00032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 0 screenA322300Rows00000_00032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows00032_00064 : List CellEndpoint := [
  ⟨5908204,6096521⟩,
  ⟨5898358,6086671⟩,
  ⟨5888783,6077100⟩,
  ⟨5879463,6067793⟩,
  ⟨5870386,6058735⟩,
  ⟨5861537,6049913⟩,
  ⟨5852906,6041315⟩,
  ⟨5844482,6032928⟩,
  ⟨5836255,6024744⟩,
  ⟨5828216,6016751⟩,
  ⟨5820355,6008941⟩,
  ⟨5812666,6001305⟩,
  ⟨5805140,5993837⟩,
  ⟨5797771,5986527⟩,
  ⟨5790551,5979370⟩,
  ⟨5783475,5972359⟩,
  ⟨5776537,5965488⟩,
  ⟨5769732,5958751⟩,
  ⟨5763054,5952144⟩,
  ⟨5756498,5945660⟩,
  ⟨5750061,5939296⟩,
  ⟨5743737,5933047⟩,
  ⟨5737523,5926908⟩,
  ⟨5731414,5920877⟩,
  ⟨5725408,5914948⟩,
  ⟨5719500,5909119⟩,
  ⟨5713688,5903385⟩,
  ⟨5707968,5897745⟩,
  ⟨5702337,5892194⟩,
  ⟨5696793,5886731⟩,
  ⟨5691332,5881351⟩,
  ⟨5685953,5876053⟩
]

theorem screenA322300Block00032_00064 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00032 screenA322300Boundary00064 screenA322300Rows00032_00064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 32 screenA322300Rows00032_00064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows00064_00096 : List CellEndpoint := [
  ⟨5680652,5870834⟩,
  ⟨5675428,5865692⟩,
  ⟨5670277,5860624⟩,
  ⟨5665199,5855628⟩,
  ⟨5660190,5850702⟩,
  ⟨5655250,5845844⟩,
  ⟨5650376,5841053⟩,
  ⟨5645565,5836325⟩,
  ⟨5640818,5831661⟩,
  ⟨5636131,5827057⟩,
  ⟨5631504,5822512⟩,
  ⟨5626934,5818025⟩,
  ⟨5622421,5813594⟩,
  ⟨5617962,5809219⟩,
  ⟨5613558,5804896⟩,
  ⟨5609205,5800626⟩,
  ⟨5604903,5796406⟩,
  ⟨5600651,5792236⟩,
  ⟨5596448,5788114⟩,
  ⟨5592291,5784039⟩,
  ⟨5588182,5780011⟩,
  ⟨5584117,5776028⟩,
  ⟨5580097,5772088⟩,
  ⟨5576120,5768192⟩,
  ⟨5572185,5764338⟩,
  ⟨5568292,5760525⟩,
  ⟨5564439,5756752⟩,
  ⟨5560626,5753019⟩,
  ⟨5556851,5749324⟩,
  ⟨5553115,5745667⟩,
  ⟨5549416,5742047⟩,
  ⟨5545753,5738463⟩
]

theorem screenA322300Block00064_00096 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00064 screenA322300Boundary00096 screenA322300Rows00064_00096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 64 screenA322300Rows00064_00096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows00096_00128 : List CellEndpoint := [
  ⟨5542126,5734914⟩,
  ⟨5538534,5731400⟩,
  ⟨5534976,5727921⟩,
  ⟨5531452,5724474⟩,
  ⟨5527961,5721060⟩,
  ⟨5524502,5717679⟩,
  ⟨5521075,5714329⟩,
  ⟨5517679,5711009⟩,
  ⟨5514313,5707720⟩,
  ⟨5510978,5704461⟩,
  ⟨5507672,5701230⟩,
  ⟨5504395,5698029⟩,
  ⟨5501146,5694855⟩,
  ⟨5497926,5691709⟩,
  ⟨5494732,5688591⟩,
  ⟨5491566,5685498⟩,
  ⟨5488426,5682432⟩,
  ⟨5485312,5679392⟩,
  ⟨5482223,5676377⟩,
  ⟨5479160,5673387⟩,
  ⟨5476121,5670421⟩,
  ⟨5473107,5667479⟩,
  ⟨5470116,5664561⟩,
  ⟨5467149,5661666⟩,
  ⟨5464205,5658794⟩,
  ⟨5461284,5655945⟩,
  ⟨5458386,5653117⟩,
  ⟨5455509,5650311⟩,
  ⟨5452654,5647527⟩,
  ⟨5449820,5644764⟩,
  ⟨5447008,5642021⟩,
  ⟨5444216,5639299⟩
]

theorem screenA322300Block00096_00128 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00096 screenA322300Boundary00128 screenA322300Rows00096_00128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 96 screenA322300Rows00096_00128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows00128_00160 : List CellEndpoint := [
  ⟨5441444,5636597⟩,
  ⟨5438693,5633915⟩,
  ⟨5435961,5631253⟩,
  ⟨5433249,5628609⟩,
  ⟨5430556,5625985⟩,
  ⟨5427882,5623379⟩,
  ⟨5425227,5620792⟩,
  ⟨5422590,5618222⟩,
  ⟨5419971,5615671⟩,
  ⟨5417370,5613137⟩,
  ⟨5414787,5610621⟩,
  ⟨5412221,5608121⟩,
  ⟨5409672,5605639⟩,
  ⟨5407140,5603173⟩,
  ⟨5404625,5600724⟩,
  ⟨5402126,5598291⟩,
  ⟨5399643,5595873⟩,
  ⟨5397177,5593472⟩,
  ⟨5394726,5591086⟩,
  ⟨5392291,5588715⟩,
  ⟨5389871,5586360⟩,
  ⟨5387466,5584019⟩,
  ⟨5385076,5581693⟩,
  ⟨5382701,5579382⟩,
  ⟨5380341,5577085⟩,
  ⟨5377995,5574803⟩,
  ⟨5375663,5572534⟩,
  ⟨5373346,5570279⟩,
  ⟨5371042,5568038⟩,
  ⟨5368752,5565810⟩,
  ⟨5366475,5563596⟩,
  ⟨5364212,5561394⟩
]

theorem screenA322300Block00128_00160 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00128 screenA322300Boundary00160 screenA322300Rows00128_00160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 128 screenA322300Rows00128_00160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows00160_00192 : List CellEndpoint := [
  ⟨5361962,5559206⟩,
  ⟨5359725,5557030⟩,
  ⟨5357501,5554868⟩,
  ⟨5355290,5552717⟩,
  ⟨5353091,5550579⟩,
  ⟨5350905,5548454⟩,
  ⟨5348731,5546340⟩,
  ⟨5346570,5544238⟩,
  ⟨5344420,5542148⟩,
  ⟨5342282,5540070⟩,
  ⟨5340156,5538004⟩,
  ⟨5338041,5535948⟩,
  ⟨5335938,5533904⟩,
  ⟨5333846,5531871⟩,
  ⟨5331766,5529850⟩,
  ⟨5329697,5527839⟩,
  ⟨5327638,5525838⟩,
  ⟨5325591,5523849⟩,
  ⟨5323554,5521870⟩,
  ⟨5321528,5519901⟩,
  ⟨5319512,5517943⟩,
  ⟨5317507,5515995⟩,
  ⟨5315512,5514057⟩,
  ⟨5313527,5512129⟩,
  ⟨5311552,5510211⟩,
  ⟨5309587,5508303⟩,
  ⟨5307632,5506404⟩,
  ⟨5305687,5504515⟩,
  ⟨5303752,5502635⟩,
  ⟨5301826,5500765⟩,
  ⟨5299909,5498904⟩,
  ⟨5298002,5497052⟩
]

theorem screenA322300Block00160_00192 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00160 screenA322300Boundary00192 screenA322300Rows00160_00192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 160 screenA322300Rows00160_00192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows00192_00224 : List CellEndpoint := [
  ⟨5296104,5495209⟩,
  ⟨5294215,5493376⟩,
  ⟨5292336,5491551⟩,
  ⟨5290465,5489735⟩,
  ⟨5288603,5487928⟩,
  ⟨5286750,5486129⟩,
  ⟨5284906,5484339⟩,
  ⟨5283071,5482557⟩,
  ⟨5281244,5480784⟩,
  ⟨5279425,5479019⟩,
  ⟨5277615,5477262⟩,
  ⟨5275813,5475514⟩,
  ⟨5274020,5473773⟩,
  ⟨5272234,5472041⟩,
  ⟨5270457,5470316⟩,
  ⟨5268688,5468600⟩,
  ⟨5266926,5466891⟩,
  ⟨5265173,5465189⟩,
  ⟨5263427,5463496⟩,
  ⟨5261689,5461810⟩,
  ⟨5259959,5460131⟩,
  ⟨5258236,5458460⟩,
  ⟨5256521,5456796⟩,
  ⟨5254813,5455140⟩,
  ⟨5253112,5453490⟩,
  ⟨5251419,5451848⟩,
  ⟨5249733,5450213⟩,
  ⟨5248054,5448585⟩,
  ⟨5246383,5446964⟩,
  ⟨5244718,5445350⟩,
  ⟨5243060,5443742⟩,
  ⟨5241410,5442142⟩
]

theorem screenA322300Block00192_00224 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00192 screenA322300Boundary00224 screenA322300Rows00192_00224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 192 screenA322300Rows00192_00224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows00224_00256 : List CellEndpoint := [
  ⟨5239766,5440548⟩,
  ⟨5238129,5438961⟩,
  ⟨5236499,5437380⟩,
  ⟨5234875,5435806⟩,
  ⟨5233258,5434238⟩,
  ⟨5231648,5432677⟩,
  ⟨5230044,5431123⟩,
  ⟨5228447,5429574⟩,
  ⟨5226856,5428032⟩,
  ⟨5225271,5426496⟩,
  ⟨5223693,5424966⟩,
  ⟨5222121,5423443⟩,
  ⟨5220555,5421925⟩,
  ⟨5218995,5420414⟩,
  ⟨5217442,5418908⟩,
  ⟨5215894,5417409⟩,
  ⟨5214353,5415915⟩,
  ⟨5212817,5414427⟩,
  ⟨5211288,5412945⟩,
  ⟨5209764,5411468⟩,
  ⟨5208246,5409998⟩,
  ⟨5206734,5408533⟩,
  ⟨5205228,5407073⟩,
  ⟨5203727,5405619⟩,
  ⟨5202232,5404171⟩,
  ⟨5200742,5402728⟩,
  ⟨5199258,5401290⟩,
  ⟨5197780,5399858⟩,
  ⟨5196307,5398431⟩,
  ⟨5194839,5397010⟩,
  ⟨5193377,5395593⟩,
  ⟨5191920,5394182⟩
]

theorem screenA322300Block00224_00256 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00224 screenA322300Boundary00256 screenA322300Rows00224_00256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 224 screenA322300Rows00224_00256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows00256_00288 : List CellEndpoint := [
  ⟨5190469,5392776⟩,
  ⟨5189022,5391376⟩,
  ⟨5187581,5389980⟩,
  ⟨5186145,5388589⟩,
  ⟨5184714,5387204⟩,
  ⟨5183289,5385823⟩,
  ⟨5181868,5384448⟩,
  ⟨5180453,5383077⟩,
  ⟨5179042,5381711⟩,
  ⟨5177636,5380350⟩,
  ⟨5176236,5378994⟩,
  ⟨5174840,5377643⟩,
  ⟨5173449,5376296⟩,
  ⟨5172063,5374954⟩,
  ⟨5170681,5373617⟩,
  ⟨5169305,5372284⟩,
  ⟨5167933,5370956⟩,
  ⟨5166566,5369632⟩,
  ⟨5165203,5368313⟩,
  ⟨5163845,5366999⟩,
  ⟨5162492,5365689⟩,
  ⟨5161143,5364383⟩,
  ⟨5159798,5363082⟩,
  ⟨5158459,5361785⟩,
  ⟨5157123,5360493⟩,
  ⟨5155792,5359205⟩,
  ⟨5154466,5357921⟩,
  ⟨5153143,5356641⟩,
  ⟨5151825,5355366⟩,
  ⟨5150512,5354095⟩,
  ⟨5149202,5352828⟩,
  ⟨5147897,5351565⟩
]

theorem screenA322300Block00256_00288 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00256 screenA322300Boundary00288 screenA322300Rows00256_00288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 256 screenA322300Rows00256_00288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows00288_00320 : List CellEndpoint := [
  ⟨5146597,5350306⟩,
  ⟨5145300,5349051⟩,
  ⟨5144007,5347801⟩,
  ⟨5142719,5346554⟩,
  ⟨5141435,5345312⟩,
  ⟨5140154,5344073⟩,
  ⟨5138878,5342839⟩,
  ⟨5137606,5341608⟩,
  ⟨5136338,5340381⟩,
  ⟨5135074,5339158⟩,
  ⟨5133814,5337939⟩,
  ⟨5132557,5336724⟩,
  ⟨5131305,5335512⟩,
  ⟨5130056,5334305⟩,
  ⟨5128812,5333101⟩,
  ⟨5127571,5331900⟩,
  ⟨5126334,5330704⟩,
  ⟨5125100,5329511⟩,
  ⟨5123871,5328322⟩,
  ⟨5122645,5327136⟩,
  ⟨5121423,5325954⟩,
  ⟨5120204,5324776⟩,
  ⟨5118990,5323601⟩,
  ⟨5117778,5322430⟩,
  ⟨5116571,5321262⟩,
  ⟨5115367,5320098⟩,
  ⟨5114166,5318937⟩,
  ⟨5112970,5317780⟩,
  ⟨5111776,5316626⟩,
  ⟨5110586,5315476⟩,
  ⟨5109400,5314329⟩,
  ⟨5108217,5313185⟩
]

theorem screenA322300Block00288_00320 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00288 screenA322300Boundary00320 screenA322300Rows00288_00320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 288 screenA322300Rows00288_00320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows00320_00352 : List CellEndpoint := [
  ⟨5107038,5312045⟩,
  ⟨5105862,5310908⟩,
  ⟨5104689,5309774⟩,
  ⟨5103520,5308644⟩,
  ⟨5102354,5307516⟩,
  ⟨5101191,5306393⟩,
  ⟨5100032,5305272⟩,
  ⟨5098876,5304154⟩,
  ⟨5097723,5303040⟩,
  ⟨5096573,5301929⟩,
  ⟨5095427,5300821⟩,
  ⟨5094284,5299716⟩,
  ⟨5093144,5298615⟩,
  ⟨5092008,5297516⟩,
  ⟨5090874,5296421⟩,
  ⟨5089744,5295328⟩,
  ⟨5088617,5294239⟩,
  ⟨5087493,5293152⟩,
  ⟨5086372,5292069⟩,
  ⟨5085254,5290989⟩,
  ⟨5084139,5289911⟩,
  ⟨5083027,5288837⟩,
  ⟨5081918,5287765⟩,
  ⟨5080812,5286697⟩,
  ⟨5079710,5285631⟩,
  ⟨5078610,5284568⟩,
  ⟨5077513,5283509⟩,
  ⟨5076419,5282452⟩,
  ⟨5075328,5281397⟩,
  ⟨5074240,5280346⟩,
  ⟨5073154,5279297⟩,
  ⟨5072072,5278252⟩
]

theorem screenA322300Block00320_00352 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00320 screenA322300Boundary00352 screenA322300Rows00320_00352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 320 screenA322300Rows00320_00352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows00352_00384 : List CellEndpoint := [
  ⟨5070992,5277209⟩,
  ⟨5069916,5276169⟩,
  ⟨5068842,5275131⟩,
  ⟨5067771,5274096⟩,
  ⟨5066702,5273064⟩,
  ⟨5065637,5272035⟩,
  ⟨5064574,5271009⟩,
  ⟨5063514,5269985⟩,
  ⟨5062457,5268963⟩,
  ⟨5061402,5267945⟩,
  ⟨5060351,5266929⟩,
  ⟨5059302,5265916⟩,
  ⟨5058255,5264905⟩,
  ⟨5057211,5263897⟩,
  ⟨5056170,5262891⟩,
  ⟨5055132,5261888⟩,
  ⟨5054096,5260888⟩,
  ⟨5053062,5259890⟩,
  ⟨5052032,5258894⟩,
  ⟨5051004,5257901⟩,
  ⟨5049978,5256911⟩,
  ⟨5048955,5255923⟩,
  ⟨5047935,5254938⟩,
  ⟨5046917,5253955⟩,
  ⟨5045901,5252974⟩,
  ⟨5044888,5251996⟩,
  ⟨5043878,5251020⟩,
  ⟨5042870,5250047⟩,
  ⟨5041864,5249076⟩,
  ⟨5040861,5248108⟩,
  ⟨5039861,5247142⟩,
  ⟨5038863,5246178⟩
]

theorem screenA322300Block00352_00384 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00352 screenA322300Boundary00384 screenA322300Rows00352_00384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 352 screenA322300Rows00352_00384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows00384_00416 : List CellEndpoint := [
  ⟨5037867,5245217⟩,
  ⟨5036873,5244257⟩,
  ⟨5035882,5243301⟩,
  ⟨5034894,5242346⟩,
  ⟨5033908,5241394⟩,
  ⟨5032924,5240444⟩,
  ⟨5031942,5239497⟩,
  ⟨5030963,5238551⟩,
  ⟨5029986,5237608⟩,
  ⟨5029011,5236668⟩,
  ⟨5028039,5235729⟩,
  ⟨5027069,5234793⟩,
  ⟨5026101,5233859⟩,
  ⟨5025136,5232927⟩,
  ⟨5024173,5231997⟩,
  ⟨5023212,5231069⟩,
  ⟨5022253,5230144⟩,
  ⟨5021296,5229221⟩,
  ⟨5020342,5228300⟩,
  ⟨5019390,5227381⟩,
  ⟨5018440,5226464⟩,
  ⟨5017492,5225549⟩,
  ⟨5016546,5224636⟩,
  ⟨5015603,5223726⟩,
  ⟨5014662,5222818⟩,
  ⟨5013722,5221911⟩,
  ⟨5012785,5221007⟩,
  ⟨5011850,5220105⟩,
  ⟨5010918,5219205⟩,
  ⟨5009987,5218306⟩,
  ⟨5009058,5217410⟩,
  ⟨5008132,5216516⟩
]

theorem screenA322300Block00384_00416 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00384 screenA322300Boundary00416 screenA322300Rows00384_00416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 384 screenA322300Rows00384_00416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows00416_00448 : List CellEndpoint := [
  ⟨5007207,5215624⟩,
  ⟨5006285,5214734⟩,
  ⟨5005364,5213846⟩,
  ⟨5004446,5212960⟩,
  ⟨5003529,5212076⟩,
  ⟨5002615,5211193⟩,
  ⟨5001703,5210313⟩,
  ⟨5000792,5209435⟩,
  ⟨4999884,5208559⟩,
  ⟨4998978,5207684⟩,
  ⟨4998073,5206812⟩,
  ⟨4997171,5205941⟩,
  ⟨4996270,5205072⟩,
  ⟨4995372,5204206⟩,
  ⟨4994475,5203341⟩,
  ⟨4993581,5202478⟩,
  ⟨4992688,5201616⟩,
  ⟨4991797,5200757⟩,
  ⟨4990908,5199900⟩,
  ⟨4990021,5199044⟩,
  ⟨4989136,5198190⟩,
  ⟨4988253,5197338⟩,
  ⟨4987371,5196488⟩,
  ⟨4986492,5195640⟩,
  ⟨4985614,5194793⟩,
  ⟨4984738,5193948⟩,
  ⟨4983864,5193105⟩,
  ⟨4982992,5192264⟩,
  ⟨4982122,5191425⟩,
  ⟨4981253,5190587⟩,
  ⟨4980386,5189751⟩,
  ⟨4979521,5188917⟩
]

theorem screenA322300Block00416_00448 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00416 screenA322300Boundary00448 screenA322300Rows00416_00448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 416 screenA322300Rows00416_00448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows00448_00480 : List CellEndpoint := [
  ⟨4978658,5188085⟩,
  ⟨4977797,5187254⟩,
  ⟨4976937,5186425⟩,
  ⟨4976079,5185598⟩,
  ⟨4975223,5184772⟩,
  ⟨4974369,5183948⟩,
  ⟨4973516,5183126⟩,
  ⟨4972666,5182306⟩,
  ⟨4971816,5181487⟩,
  ⟨4970969,5180670⟩,
  ⟨4970123,5179855⟩,
  ⟨4969279,5179041⟩,
  ⟨4968437,5178229⟩,
  ⟨4967597,5177418⟩,
  ⟨4966758,5176609⟩,
  ⟨4965920,5175802⟩,
  ⟨4965085,5174997⟩,
  ⟨4964251,5174193⟩,
  ⟨4963419,5173390⟩,
  ⟨4962588,5172589⟩,
  ⟨4961759,5171790⟩,
  ⟨4960932,5170993⟩,
  ⟨4960106,5170197⟩,
  ⟨4959282,5169402⟩,
  ⟨4958460,5168609⟩,
  ⟨4957639,5167818⟩,
  ⟨4956820,5167028⟩,
  ⟨4956002,5166240⟩,
  ⟨4955186,5165454⟩,
  ⟨4954372,5164669⟩,
  ⟨4953559,5163885⟩,
  ⟨4952748,5163103⟩
]

theorem screenA322300Block00448_00480 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00448 screenA322300Boundary00480 screenA322300Rows00448_00480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 448 screenA322300Rows00448_00480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows00480_00512 : List CellEndpoint := [
  ⟨4951938,5162323⟩,
  ⟨4951130,5161544⟩,
  ⟨4950323,5160766⟩,
  ⟨4949518,5159990⟩,
  ⟨4948714,5159216⟩,
  ⟨4947912,5158443⟩,
  ⟨4947112,5157671⟩,
  ⟨4946313,5156901⟩,
  ⟨4945516,5156133⟩,
  ⟨4944720,5155365⟩,
  ⟨4943925,5154600⟩,
  ⟨4943132,5153836⟩,
  ⟨4942341,5153073⟩,
  ⟨4941551,5152312⟩,
  ⟨4940763,5151552⟩,
  ⟨4939976,5150793⟩,
  ⟨4939190,5150036⟩,
  ⟨4938406,5149281⟩,
  ⟨4937623,5148527⟩,
  ⟨4936842,5147774⟩,
  ⟨4936063,5147023⟩,
  ⟨4935284,5146273⟩,
  ⟨4934507,5145524⟩,
  ⟨4933732,5144777⟩,
  ⟨4932958,5144031⟩,
  ⟨4932186,5143287⟩,
  ⟨4931414,5142544⟩,
  ⟨4930645,5141802⟩,
  ⟨4929876,5141062⟩,
  ⟨4929109,5140323⟩,
  ⟨4928344,5139585⟩,
  ⟨4927580,5138849⟩
]

theorem screenA322300Block00480_00512 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00480 screenA322300Boundary00512 screenA322300Rows00480_00512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 480 screenA322300Rows00480_00512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows00000_00064 : List CellEndpoint := screenA322300Rows00000_00032++screenA322300Rows00032_00064
theorem screenA322300Block00000_00064 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00000 screenA322300Boundary00064 screenA322300Rows00000_00064 :=
  screenA322300Block00000_00032.append screenA322300Block00032_00064

def screenA322300Rows00064_00128 : List CellEndpoint := screenA322300Rows00064_00096++screenA322300Rows00096_00128
theorem screenA322300Block00064_00128 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00064 screenA322300Boundary00128 screenA322300Rows00064_00128 :=
  screenA322300Block00064_00096.append screenA322300Block00096_00128

def screenA322300Rows00000_00128 : List CellEndpoint := screenA322300Rows00000_00064++screenA322300Rows00064_00128
theorem screenA322300Block00000_00128 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00000 screenA322300Boundary00128 screenA322300Rows00000_00128 :=
  screenA322300Block00000_00064.append screenA322300Block00064_00128

def screenA322300Rows00128_00192 : List CellEndpoint := screenA322300Rows00128_00160++screenA322300Rows00160_00192
theorem screenA322300Block00128_00192 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00128 screenA322300Boundary00192 screenA322300Rows00128_00192 :=
  screenA322300Block00128_00160.append screenA322300Block00160_00192

def screenA322300Rows00192_00256 : List CellEndpoint := screenA322300Rows00192_00224++screenA322300Rows00224_00256
theorem screenA322300Block00192_00256 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00192 screenA322300Boundary00256 screenA322300Rows00192_00256 :=
  screenA322300Block00192_00224.append screenA322300Block00224_00256

def screenA322300Rows00128_00256 : List CellEndpoint := screenA322300Rows00128_00192++screenA322300Rows00192_00256
theorem screenA322300Block00128_00256 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00128 screenA322300Boundary00256 screenA322300Rows00128_00256 :=
  screenA322300Block00128_00192.append screenA322300Block00192_00256

def screenA322300Rows00000_00256 : List CellEndpoint := screenA322300Rows00000_00128++screenA322300Rows00128_00256
theorem screenA322300Block00000_00256 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00000 screenA322300Boundary00256 screenA322300Rows00000_00256 :=
  screenA322300Block00000_00128.append screenA322300Block00128_00256

def screenA322300Rows00256_00320 : List CellEndpoint := screenA322300Rows00256_00288++screenA322300Rows00288_00320
theorem screenA322300Block00256_00320 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00256 screenA322300Boundary00320 screenA322300Rows00256_00320 :=
  screenA322300Block00256_00288.append screenA322300Block00288_00320

def screenA322300Rows00320_00384 : List CellEndpoint := screenA322300Rows00320_00352++screenA322300Rows00352_00384
theorem screenA322300Block00320_00384 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00320 screenA322300Boundary00384 screenA322300Rows00320_00384 :=
  screenA322300Block00320_00352.append screenA322300Block00352_00384

def screenA322300Rows00256_00384 : List CellEndpoint := screenA322300Rows00256_00320++screenA322300Rows00320_00384
theorem screenA322300Block00256_00384 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00256 screenA322300Boundary00384 screenA322300Rows00256_00384 :=
  screenA322300Block00256_00320.append screenA322300Block00320_00384

def screenA322300Rows00384_00448 : List CellEndpoint := screenA322300Rows00384_00416++screenA322300Rows00416_00448
theorem screenA322300Block00384_00448 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00384 screenA322300Boundary00448 screenA322300Rows00384_00448 :=
  screenA322300Block00384_00416.append screenA322300Block00416_00448

def screenA322300Rows00448_00512 : List CellEndpoint := screenA322300Rows00448_00480++screenA322300Rows00480_00512
theorem screenA322300Block00448_00512 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00448 screenA322300Boundary00512 screenA322300Rows00448_00512 :=
  screenA322300Block00448_00480.append screenA322300Block00480_00512

def screenA322300Rows00384_00512 : List CellEndpoint := screenA322300Rows00384_00448++screenA322300Rows00448_00512
theorem screenA322300Block00384_00512 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00384 screenA322300Boundary00512 screenA322300Rows00384_00512 :=
  screenA322300Block00384_00448.append screenA322300Block00448_00512

def screenA322300Rows00256_00512 : List CellEndpoint := screenA322300Rows00256_00384++screenA322300Rows00384_00512
theorem screenA322300Block00256_00512 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00256 screenA322300Boundary00512 screenA322300Rows00256_00512 :=
  screenA322300Block00256_00384.append screenA322300Block00384_00512

def screenA322300Rows00000_00512 : List CellEndpoint := screenA322300Rows00000_00256++screenA322300Rows00256_00512
theorem screenA322300Block00000_00512 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00000 screenA322300Boundary00512 screenA322300Rows00000_00512 :=
  screenA322300Block00000_00256.append screenA322300Block00256_00512

end V8.RealModel.ScreenGrid
