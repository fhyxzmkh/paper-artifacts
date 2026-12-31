import V8Math.ScreenB536700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB536700Rows00000_00032 : List CellEndpoint := [
  ⟨7045740,8000000⟩,
  ⟨6850114,7197135⟩,
  ⟨6733149,7005580⟩,
  ⟨6648963,6891153⟩,
  ⟨6582953,6808845⟩,
  ⟨6528544,6744337⟩,
  ⟨6482201,6691187⟩,
  ⟨6441798,6645931⟩,
  ⟨6405959,6606488⟩,
  ⟨6373736,6571509⟩,
  ⟨6344452,6540067⟩,
  ⟨6317605,6511500⟩,
  ⟨6292811,6485314⟩,
  ⟨6269772,6461136⟩,
  ⟨6248250,6438673⟩,
  ⟨6228054,6417693⟩,
  ⟨6209026,6398008⟩,
  ⟨6191034,6379464⟩,
  ⟨6173969,6361932⟩,
  ⟨6157738,6345307⟩,
  ⟨6142261,6329495⟩,
  ⟨6127470,6314420⟩,
  ⟨6113305,6300015⟩,
  ⟨6099713,6286220⟩,
  ⟨6086648,6272986⟩,
  ⟨6074072,6260267⟩,
  ⟨6061946,6248023⟩,
  ⟨6050239,6236220⟩,
  ⟨6038923,6224826⟩,
  ⟨6027972,6213813⟩,
  ⟨6017361,6203156⟩,
  ⟨6007070,6192831⟩
]

theorem screenB536700Block00000_00032 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00000 screenB536700Boundary00032 screenB536700Rows00000_00032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 0 screenB536700Rows00000_00032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows00032_00064 : List CellEndpoint := [
  ⟨5997081,6182819⟩,
  ⟨5987374,6173100⟩,
  ⟨5977934,6163657⟩,
  ⟨5968746,6154475⟩,
  ⟨5959798,6145539⟩,
  ⟨5951076,6136836⟩,
  ⟨5942568,6128353⟩,
  ⟨5934265,6120081⟩,
  ⟨5926156,6112007⟩,
  ⟨5918233,6104123⟩,
  ⟨5910486,6096420⟩,
  ⟨5902908,6088889⟩,
  ⟨5895491,6081522⟩,
  ⟨5888229,6074313⟩,
  ⟨5881115,6067255⟩,
  ⟨5874143,6060340⟩,
  ⟨5867307,6053564⟩,
  ⟨5860601,6046921⟩,
  ⟨5854021,6040405⟩,
  ⟨5847563,6034012⟩,
  ⟨5841220,6027736⟩,
  ⟨5834990,6021574⟩,
  ⟨5828868,6015522⟩,
  ⟨5822851,6009575⟩,
  ⟨5816934,6003729⟩,
  ⟨5811114,5997982⟩,
  ⟨5805389,5992330⟩,
  ⟨5799755,5986769⟩,
  ⟨5794208,5981297⟩,
  ⟨5788747,5975911⟩,
  ⟨5783369,5970607⟩,
  ⟨5778071,5965385⟩
]

theorem screenB536700Block00032_00064 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00032 screenB536700Boundary00064 screenB536700Rows00032_00064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 32 screenB536700Rows00032_00064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows00064_00096 : List CellEndpoint := [
  ⟨5772850,5960240⟩,
  ⟨5767704,5955171⟩,
  ⟨5762632,5950175⟩,
  ⟨5757631,5945251⟩,
  ⟨5752699,5940396⟩,
  ⟨5747834,5935608⟩,
  ⟨5743034,5930885⟩,
  ⟨5738297,5926226⟩,
  ⟨5733622,5921628⟩,
  ⟨5729007,5917091⟩,
  ⟨5724451,5912612⟩,
  ⟨5719952,5908190⟩,
  ⟨5715508,5903823⟩,
  ⟨5711118,5899511⟩,
  ⟨5706781,5895251⟩,
  ⟨5702496,5891043⟩,
  ⟨5698261,5886885⟩,
  ⟨5694075,5882775⟩,
  ⟨5689936,5878714⟩,
  ⟨5685845,5874699⟩,
  ⟨5681799,5870730⟩,
  ⟨5677798,5866805⟩,
  ⟨5673840,5862923⟩,
  ⟨5669926,5859084⟩,
  ⟨5666052,5855287⟩,
  ⟨5662220,5851530⟩,
  ⟨5658428,5847813⟩,
  ⟨5654674,5844135⟩,
  ⟨5650959,5840494⟩,
  ⟨5647282,5836892⟩,
  ⟨5643641,5833325⟩,
  ⟨5640036,5829794⟩
]

theorem screenB536700Block00064_00096 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00064 screenB536700Boundary00096 screenB536700Rows00064_00096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 64 screenB536700Rows00064_00096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows00096_00128 : List CellEndpoint := [
  ⟨5636466,5826298⟩,
  ⟨5632931,5822837⟩,
  ⟨5629429,5819409⟩,
  ⟨5625961,5816014⟩,
  ⟨5622525,5812651⟩,
  ⟨5619122,5809320⟩,
  ⟨5615749,5806020⟩,
  ⟨5612407,5802750⟩,
  ⟨5609096,5799510⟩,
  ⟨5605813,5796300⟩,
  ⟨5602560,5793118⟩,
  ⟨5599336,5789965⟩,
  ⟨5596139,5786839⟩,
  ⟨5592970,5783740⟩,
  ⟨5589828,5780669⟩,
  ⟨5586712,5777623⟩,
  ⟨5583623,5774604⟩,
  ⟨5580559,5771609⟩,
  ⟨5577520,5768640⟩,
  ⟨5574506,5765695⟩,
  ⟨5571516,5762774⟩,
  ⟨5568551,5759877⟩,
  ⟨5565609,5757003⟩,
  ⟨5562690,5754152⟩,
  ⟨5559794,5751324⟩,
  ⟨5556920,5748518⟩,
  ⟨5554068,5745733⟩,
  ⟨5551238,5742970⟩,
  ⟨5548430,5740229⟩,
  ⟨5545642,5737508⟩,
  ⟨5542876,5734807⟩,
  ⟨5540129,5732127⟩
]

theorem screenB536700Block00096_00128 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00096 screenB536700Boundary00128 screenB536700Rows00096_00128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 96 screenB536700Rows00096_00128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows00128_00160 : List CellEndpoint := [
  ⟨5537403,5729466⟩,
  ⟨5534697,5726825⟩,
  ⟨5532010,5724204⟩,
  ⟨5529342,5721601⟩,
  ⟨5526693,5719017⟩,
  ⟨5524063,5716451⟩,
  ⟨5521451,5713904⟩,
  ⟨5518858,5711374⟩,
  ⟨5516282,5708862⟩,
  ⟨5513724,5706367⟩,
  ⟨5511183,5703890⟩,
  ⟨5508660,5701429⟩,
  ⟨5506153,5698985⟩,
  ⟨5503663,5696558⟩,
  ⟨5501189,5694146⟩,
  ⟨5498732,5691751⟩,
  ⟨5496290,5689371⟩,
  ⟨5493864,5687007⟩,
  ⟨5491454,5684658⟩,
  ⟨5489059,5682324⟩,
  ⟨5486680,5680006⟩,
  ⟨5484315,5677702⟩,
  ⟨5481965,5675412⟩,
  ⟨5479630,5673137⟩,
  ⟨5477309,5670876⟩,
  ⟨5475002,5668629⟩,
  ⟨5472709,5666396⟩,
  ⟨5470430,5664176⟩,
  ⟨5468165,5661970⟩,
  ⟨5465913,5659777⟩,
  ⟨5463675,5657598⟩,
  ⟨5461449,5655431⟩
]

theorem screenB536700Block00128_00160 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00128 screenB536700Boundary00160 screenB536700Rows00128_00160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 128 screenB536700Rows00128_00160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows00160_00192 : List CellEndpoint := [
  ⟨5459237,5653277⟩,
  ⟨5457038,5651136⟩,
  ⟨5454851,5649007⟩,
  ⟨5452677,5646890⟩,
  ⟨5450515,5644786⟩,
  ⟨5448366,5642694⟩,
  ⟨5446229,5640614⟩,
  ⟨5444103,5638545⟩,
  ⟨5441990,5636488⟩,
  ⟨5439888,5634443⟩,
  ⟨5437798,5632409⟩,
  ⟨5435719,5630386⟩,
  ⟨5433652,5628375⟩,
  ⟨5431595,5626374⟩,
  ⟨5429550,5624384⟩,
  ⟨5427516,5622405⟩,
  ⟨5425492,5620437⟩,
  ⟨5423480,5618479⟩,
  ⟨5421477,5616532⟩,
  ⟨5419486,5614594⟩,
  ⟨5417504,5612667⟩,
  ⟨5415533,5610750⟩,
  ⟨5413572,5608843⟩,
  ⟨5411621,5606946⟩,
  ⟨5409680,5605059⟩,
  ⟨5407749,5603181⟩,
  ⟨5405827,5601312⟩,
  ⟨5403915,5599454⟩,
  ⟨5402013,5597604⟩,
  ⟨5400120,5595764⟩,
  ⟨5398236,5593933⟩,
  ⟨5396362,5592111⟩
]

theorem screenB536700Block00160_00192 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00160 screenB536700Boundary00192 screenB536700Rows00160_00192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 160 screenB536700Rows00160_00192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows00192_00224 : List CellEndpoint := [
  ⟨5394496,5590297⟩,
  ⟨5392640,5588493⟩,
  ⟨5390793,5586698⟩,
  ⟨5388954,5584911⟩,
  ⟨5387124,5583133⟩,
  ⟨5385303,5581363⟩,
  ⟨5383491,5579602⟩,
  ⟨5381687,5577849⟩,
  ⟨5379891,5576104⟩,
  ⟨5378104,5574368⟩,
  ⟨5376325,5572639⟩,
  ⟨5374555,5570919⟩,
  ⟨5372792,5569207⟩,
  ⟨5371037,5567502⟩,
  ⟨5369291,5565806⟩,
  ⟨5367552,5564117⟩,
  ⟨5365821,5562435⟩,
  ⟨5364098,5560762⟩,
  ⟨5362383,5559096⟩,
  ⟨5360675,5557437⟩,
  ⟨5358974,5555786⟩,
  ⟨5357282,5554142⟩,
  ⟨5355596,5552505⟩,
  ⟨5353918,5550875⟩,
  ⟨5352247,5549253⟩,
  ⟨5350583,5547637⟩,
  ⟨5348927,5546029⟩,
  ⟨5347277,5544427⟩,
  ⟨5345635,5542833⟩,
  ⟨5343999,5541245⟩,
  ⟨5342371,5539664⟩,
  ⟨5340749,5538089⟩
]

theorem screenB536700Block00192_00224 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00192 screenB536700Boundary00224 screenB536700Rows00192_00224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 192 screenB536700Rows00192_00224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows00224_00256 : List CellEndpoint := [
  ⟨5339134,5536521⟩,
  ⟨5337525,5534960⟩,
  ⟨5335923,5533405⟩,
  ⟨5334328,5531857⟩,
  ⟨5332740,5530315⟩,
  ⟨5331158,5528780⟩,
  ⟨5329582,5527251⟩,
  ⟨5328013,5525728⟩,
  ⟨5326450,5524211⟩,
  ⟨5324893,5522700⟩,
  ⟨5323342,5521195⟩,
  ⟨5321798,5519697⟩,
  ⟨5320260,5518204⟩,
  ⟨5318727,5516718⟩,
  ⟨5317201,5515237⟩,
  ⟨5315681,5513762⟩,
  ⟨5314167,5512293⟩,
  ⟨5312658,5510829⟩,
  ⟨5311156,5509372⟩,
  ⟨5309659,5507920⟩,
  ⟨5308168,5506473⟩,
  ⟨5306682,5505032⟩,
  ⟨5305203,5503597⟩,
  ⟨5303728,5502167⟩,
  ⟨5302260,5500742⟩,
  ⟨5300797,5499323⟩,
  ⟨5299339,5497910⟩,
  ⟨5297887,5496501⟩,
  ⟨5296440,5495098⟩,
  ⟨5294998,5493700⟩,
  ⟨5293562,5492307⟩,
  ⟨5292131,5490920⟩
]

theorem screenB536700Block00224_00256 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00224 screenB536700Boundary00256 screenB536700Rows00224_00256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 224 screenB536700Rows00224_00256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows00256_00288 : List CellEndpoint := [
  ⟨5290705,5489537⟩,
  ⟨5289285,5488160⟩,
  ⟨5287869,5486787⟩,
  ⟨5286459,5485420⟩,
  ⟨5285054,5484057⟩,
  ⟨5283653,5482700⟩,
  ⟨5282258,5481347⟩,
  ⟨5280868,5479999⟩,
  ⟨5279482,5478656⟩,
  ⟨5278102,5477318⟩,
  ⟨5276726,5475984⟩,
  ⟨5275355,5474655⟩,
  ⟨5273989,5473331⟩,
  ⟨5272628,5472011⟩,
  ⟨5271271,5470696⟩,
  ⟨5269919,5469386⟩,
  ⟨5268572,5468080⟩,
  ⟨5267229,5466779⟩,
  ⟨5265891,5465482⟩,
  ⟨5264557,5464189⟩,
  ⟨5263228,5462901⟩,
  ⟨5261903,5461618⟩,
  ⟨5260583,5460338⟩,
  ⟨5259267,5459063⟩,
  ⟨5257956,5457792⟩,
  ⟨5256649,5456526⟩,
  ⟨5255346,5455264⟩,
  ⟨5254048,5454006⟩,
  ⟨5252754,5452752⟩,
  ⟨5251464,5451502⟩,
  ⟨5250178,5450256⟩,
  ⟨5248896,5449015⟩
]

theorem screenB536700Block00256_00288 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00256 screenB536700Boundary00288 screenB536700Rows00256_00288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 256 screenB536700Rows00256_00288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows00288_00320 : List CellEndpoint := [
  ⟨5247619,5447777⟩,
  ⟨5246346,5446543⟩,
  ⟨5245077,5445314⟩,
  ⟨5243811,5444088⟩,
  ⟨5242550,5442867⟩,
  ⟨5241293,5441649⟩,
  ⟨5240040,5440435⟩,
  ⟨5238791,5439225⟩,
  ⟨5237546,5438019⟩,
  ⟨5236305,5436817⟩,
  ⟨5235067,5435619⟩,
  ⟨5233834,5434424⟩,
  ⟨5232604,5433233⟩,
  ⟨5231378,5432046⟩,
  ⟨5230156,5430862⟩,
  ⟨5228938,5429682⟩,
  ⟨5227723,5428506⟩,
  ⟨5226512,5427334⟩,
  ⟨5225305,5426165⟩,
  ⟨5224101,5424999⟩,
  ⟨5222902,5423837⟩,
  ⟨5221705,5422679⟩,
  ⟨5220513,5421524⟩,
  ⟨5219323,5420373⟩,
  ⟨5218138,5419225⟩,
  ⟨5216956,5418080⟩,
  ⟨5215777,5416939⟩,
  ⟨5214602,5415802⟩,
  ⟨5213431,5414668⟩,
  ⟨5212263,5413537⟩,
  ⟨5211098,5412409⟩,
  ⟨5209937,5411285⟩
]

theorem screenB536700Block00288_00320 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00288 screenB536700Boundary00320 screenB536700Rows00288_00320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 288 screenB536700Rows00288_00320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows00320_00352 : List CellEndpoint := [
  ⟨5208779,5410164⟩,
  ⟨5207624,5409047⟩,
  ⟨5206473,5407932⟩,
  ⟨5205325,5406821⟩,
  ⟨5204181,5405713⟩,
  ⟨5203039,5404609⟩,
  ⟨5201901,5403507⟩,
  ⟨5200766,5402409⟩,
  ⟨5199635,5401314⟩,
  ⟨5198507,5400221⟩,
  ⟨5197381,5399133⟩,
  ⟨5196259,5398047⟩,
  ⟨5195140,5396964⟩,
  ⟨5194025,5395884⟩,
  ⟨5192912,5394807⟩,
  ⟨5191803,5393734⟩,
  ⟨5190696,5392663⟩,
  ⟨5189593,5391595⟩,
  ⟨5188492,5390530⟩,
  ⟨5187395,5389469⟩,
  ⟨5186301,5388410⟩,
  ⟨5185209,5387354⟩,
  ⟨5184121,5386301⟩,
  ⟨5183036,5385251⟩,
  ⟨5181953,5384203⟩,
  ⟨5180874,5383159⟩,
  ⟨5179797,5382117⟩,
  ⟨5178723,5381078⟩,
  ⟨5177652,5380042⟩,
  ⟨5176584,5379009⟩,
  ⟨5175519,5377979⟩,
  ⟨5174457,5376951⟩
]

theorem screenB536700Block00320_00352 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00320 screenB536700Boundary00352 screenB536700Rows00320_00352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 320 screenB536700Rows00320_00352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows00352_00384 : List CellEndpoint := [
  ⟨5173397,5375926⟩,
  ⟨5172340,5374904⟩,
  ⟨5171286,5373884⟩,
  ⟨5170235,5372868⟩,
  ⟨5169187,5371853⟩,
  ⟨5168141,5370842⟩,
  ⟨5167098,5369833⟩,
  ⟨5166058,5368827⟩,
  ⟨5165020,5367823⟩,
  ⟨5163985,5366822⟩,
  ⟨5162953,5365824⟩,
  ⟨5161923,5364828⟩,
  ⟨5160896,5363835⟩,
  ⟨5159872,5362844⟩,
  ⟨5158850,5361856⟩,
  ⟨5157831,5360871⟩,
  ⟨5156814,5359887⟩,
  ⟨5155800,5358907⟩,
  ⟨5154789,5357929⟩,
  ⟨5153780,5356953⟩,
  ⟨5152774,5355980⟩,
  ⟨5151770,5355009⟩,
  ⟨5150768,5354041⟩,
  ⟨5149769,5353075⟩,
  ⟨5148773,5352112⟩,
  ⟨5147779,5351150⟩,
  ⟨5146787,5350192⟩,
  ⟨5145798,5349235⟩,
  ⟨5144812,5348282⟩,
  ⟨5143827,5347330⟩,
  ⟨5142845,5346381⟩,
  ⟨5141866,5345434⟩
]

theorem screenB536700Block00352_00384 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00352 screenB536700Boundary00384 screenB536700Rows00352_00384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 352 screenB536700Rows00352_00384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows00384_00416 : List CellEndpoint := [
  ⟨5140889,5344489⟩,
  ⟨5139914,5343547⟩,
  ⟨5138942,5342607⟩,
  ⟨5137972,5341669⟩,
  ⟨5137004,5340733⟩,
  ⟨5136038,5339800⟩,
  ⟨5135075,5338869⟩,
  ⟨5134114,5337940⟩,
  ⟨5133156,5337014⟩,
  ⟨5132200,5336090⟩,
  ⟨5131246,5335167⟩,
  ⟨5130294,5334247⟩,
  ⟨5129344,5333330⟩,
  ⟨5128397,5332414⟩,
  ⟨5127452,5331501⟩,
  ⟨5126509,5330589⟩,
  ⟨5125568,5329680⟩,
  ⟨5124630,5328773⟩,
  ⟨5123693,5327868⟩,
  ⟨5122759,5326965⟩,
  ⟨5121827,5326065⟩,
  ⟨5120897,5325166⟩,
  ⟨5119969,5324269⟩,
  ⟨5119044,5323375⟩,
  ⟨5118120,5322482⟩,
  ⟨5117199,5321592⟩,
  ⟨5116279,5320704⟩,
  ⟨5115362,5319817⟩,
  ⟨5114447,5318933⟩,
  ⟨5113534,5318051⟩,
  ⟨5112623,5317170⟩,
  ⟨5111714,5316292⟩
]

theorem screenB536700Block00384_00416 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00384 screenB536700Boundary00416 screenB536700Rows00384_00416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 384 screenB536700Rows00384_00416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows00416_00448 : List CellEndpoint := [
  ⟨5110807,5315416⟩,
  ⟨5109902,5314541⟩,
  ⟨5108999,5313669⟩,
  ⟨5108098,5312798⟩,
  ⟨5107199,5311930⟩,
  ⟨5106302,5311063⟩,
  ⟨5105407,5310198⟩,
  ⟨5104514,5309336⟩,
  ⟨5103623,5308475⟩,
  ⟨5102733,5307616⟩,
  ⟨5101846,5306759⟩,
  ⟨5100961,5305903⟩,
  ⟨5100078,5305050⟩,
  ⟨5099196,5304199⟩,
  ⟨5098317,5303349⟩,
  ⟨5097439,5302501⟩,
  ⟨5096563,5301655⟩,
  ⟨5095689,5300811⟩,
  ⟨5094817,5299969⟩,
  ⟨5093947,5299129⟩,
  ⟨5093079,5298290⟩,
  ⟨5092213,5297453⟩,
  ⟨5091348,5296618⟩,
  ⟨5090485,5295785⟩,
  ⟨5089624,5294953⟩,
  ⟨5088765,5294123⟩,
  ⟨5087908,5293295⟩,
  ⟨5087052,5292469⟩,
  ⟨5086199,5291645⟩,
  ⟨5085347,5290822⟩,
  ⟨5084496,5290001⟩,
  ⟨5083648,5289181⟩
]

theorem screenB536700Block00416_00448 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00416 screenB536700Boundary00448 screenB536700Rows00416_00448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 416 screenB536700Rows00416_00448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows00448_00480 : List CellEndpoint := [
  ⟨5082801,5288364⟩,
  ⟨5081956,5287548⟩,
  ⟨5081113,5286734⟩,
  ⟨5080272,5285921⟩,
  ⟨5079432,5285110⟩,
  ⟨5078594,5284301⟩,
  ⟨5077758,5283494⟩,
  ⟨5076924,5282688⟩,
  ⟨5076091,5281884⟩,
  ⟨5075260,5281081⟩,
  ⟨5074430,5280280⟩,
  ⟨5073602,5279481⟩,
  ⟨5072776,5278683⟩,
  ⟨5071952,5277887⟩,
  ⟨5071129,5277093⟩,
  ⟨5070308,5276300⟩,
  ⟨5069488,5275509⟩,
  ⟨5068671,5274719⟩,
  ⟨5067854,5273931⟩,
  ⟨5067040,5273145⟩,
  ⟨5066227,5272360⟩,
  ⟨5065415,5271577⟩,
  ⟨5064606,5270795⟩,
  ⟨5063797,5270015⟩,
  ⟨5062991,5269236⟩,
  ⟨5062186,5268459⟩,
  ⟨5061382,5267684⟩,
  ⟨5060581,5266910⟩,
  ⟨5059780,5266137⟩,
  ⟨5058982,5265366⟩,
  ⟨5058184,5264597⟩,
  ⟨5057389,5263829⟩
]

theorem screenB536700Block00448_00480 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00448 screenB536700Boundary00480 screenB536700Rows00448_00480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 448 screenB536700Rows00448_00480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows00480_00512 : List CellEndpoint := [
  ⟨5056595,5263062⟩,
  ⟨5055802,5262297⟩,
  ⟨5055011,5261534⟩,
  ⟨5054222,5260772⟩,
  ⟨5053434,5260011⟩,
  ⟨5052647,5259252⟩,
  ⟨5051862,5258494⟩,
  ⟨5051079,5257738⟩,
  ⟨5050297,5256983⟩,
  ⟨5049516,5256230⟩,
  ⟨5048737,5255478⟩,
  ⟨5047960,5254728⟩,
  ⟨5047183,5253979⟩,
  ⟨5046409,5253231⟩,
  ⟨5045636,5252485⟩,
  ⟨5044864,5251740⟩,
  ⟨5044094,5250997⟩,
  ⟨5043325,5250255⟩,
  ⟨5042557,5249514⟩,
  ⟨5041791,5248775⟩,
  ⟨5041027,5248038⟩,
  ⟨5040264,5247301⟩,
  ⟨5039502,5246566⟩,
  ⟨5038742,5245832⟩,
  ⟨5037983,5245100⟩,
  ⟨5037225,5244369⟩,
  ⟨5036469,5243640⟩,
  ⟨5035714,5242911⟩,
  ⟨5034961,5242184⟩,
  ⟨5034209,5241459⟩,
  ⟨5033458,5240735⟩,
  ⟨5032709,5240012⟩
]

theorem screenB536700Block00480_00512 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00480 screenB536700Boundary00512 screenB536700Rows00480_00512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 480 screenB536700Rows00480_00512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows00512_00544 : List CellEndpoint := [
  ⟨5031961,5239290⟩,
  ⟨5031215,5238570⟩,
  ⟨5030469,5237851⟩,
  ⟨5029726,5237133⟩,
  ⟨5028983,5236417⟩,
  ⟨5028242,5235702⟩,
  ⟨5027502,5234988⟩,
  ⟨5026763,5234275⟩,
  ⟨5026026,5233564⟩,
  ⟨5025290,5232854⟩,
  ⟨5024556,5232146⟩,
  ⟨5023822,5231438⟩,
  ⟨5023090,5230732⟩,
  ⟨5022360,5230027⟩,
  ⟨5021630,5229324⟩,
  ⟨5020902,5228621⟩,
  ⟨5020175,5227920⟩,
  ⟨5019450,5227220⟩,
  ⟨5018725,5226521⟩,
  ⟨5018002,5225824⟩,
  ⟨5017280,5225128⟩,
  ⟨5016560,5224433⟩,
  ⟨5015841,5223739⟩,
  ⟨5015123,5223046⟩,
  ⟨5014406,5222355⟩,
  ⟨5013690,5221665⟩,
  ⟨5012976,5220976⟩,
  ⟨5012263,5220288⟩,
  ⟨5011551,5219602⟩,
  ⟨5010840,5218916⟩,
  ⟨5010131,5218232⟩,
  ⟨5009423,5217549⟩
]

theorem screenB536700Block00512_00544 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00512 screenB536700Boundary00544 screenB536700Rows00512_00544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 512 screenB536700Rows00512_00544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows00544_00576 : List CellEndpoint := [
  ⟨5008716,5216867⟩,
  ⟨5008010,5216187⟩,
  ⟨5007305,5215507⟩,
  ⟨5006602,5214829⟩,
  ⟨5005900,5214151⟩,
  ⟨5005199,5213475⟩,
  ⟨5004499,5212801⟩,
  ⟨5003800,5212127⟩,
  ⟨5003103,5211454⟩,
  ⟨5002406,5210783⟩,
  ⟨5001711,5210112⟩,
  ⟨5001017,5209443⟩,
  ⟨5000324,5208775⟩,
  ⟨4999633,5208108⟩,
  ⟨4998942,5207442⟩,
  ⟨4998253,5206777⟩,
  ⟨4997564,5206114⟩,
  ⟨4996877,5205451⟩,
  ⟨4996191,5204790⟩,
  ⟨4995506,5204130⟩,
  ⟨4994823,5203470⟩,
  ⟨4994140,5202812⟩,
  ⟨4993459,5202155⟩,
  ⟨4992778,5201499⟩,
  ⟨4992099,5200844⟩,
  ⟨4991421,5200190⟩,
  ⟨4990744,5199538⟩,
  ⟨4990068,5198886⟩,
  ⟨4989393,5198235⟩,
  ⟨4988719,5197586⟩,
  ⟨4988047,5196937⟩,
  ⟨4987375,5196290⟩
]

theorem screenB536700Block00544_00576 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00544 screenB536700Boundary00576 screenB536700Rows00544_00576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 544 screenB536700Rows00544_00576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows00576_00608 : List CellEndpoint := [
  ⟨4986704,5195643⟩,
  ⟨4986035,5194998⟩,
  ⟨4985367,5194354⟩,
  ⟨4984699,5193710⟩,
  ⟨4984033,5193068⟩,
  ⟨4983368,5192427⟩,
  ⟨4982704,5191787⟩,
  ⟨4982041,5191148⟩,
  ⟨4981379,5190509⟩,
  ⟨4980718,5189872⟩,
  ⟨4980058,5189236⟩,
  ⟨4979399,5188601⟩,
  ⟨4978741,5187967⟩,
  ⟨4978085,5187334⟩,
  ⟨4977429,5186702⟩,
  ⟨4976774,5186071⟩,
  ⟨4976120,5185441⟩,
  ⟨4975468,5184812⟩,
  ⟨4974816,5184184⟩,
  ⟨4974165,5183556⟩,
  ⟨4973516,5182930⟩,
  ⟨4972867,5182305⟩,
  ⟨4972219,5181681⟩,
  ⟨4971573,5181058⟩,
  ⟨4970927,5180436⟩,
  ⟨4970283,5179814⟩,
  ⟨4969639,5179194⟩,
  ⟨4968996,5178575⟩,
  ⟨4968355,5177956⟩,
  ⟨4967714,5177339⟩,
  ⟨4967074,5176722⟩,
  ⟨4966436,5176107⟩
]

theorem screenB536700Block00576_00608 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00576 screenB536700Boundary00608 screenB536700Rows00576_00608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 576 screenB536700Rows00576_00608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows00608_00640 : List CellEndpoint := [
  ⟨4965798,5175492⟩,
  ⟨4965161,5174879⟩,
  ⟨4964525,5174266⟩,
  ⟨4963890,5173654⟩,
  ⟨4963257,5173043⟩,
  ⟨4962624,5172433⟩,
  ⟨4961992,5171824⟩,
  ⟨4961361,5171216⟩,
  ⟨4960731,5170609⟩,
  ⟨4960101,5170003⟩,
  ⟨4959473,5169398⟩,
  ⟨4958846,5168793⟩,
  ⟨4958220,5168190⟩,
  ⟨4957594,5167587⟩,
  ⟨4956970,5166986⟩,
  ⟨4956346,5166385⟩,
  ⟨4955724,5165785⟩,
  ⟨4955102,5165186⟩,
  ⟨4954481,5164588⟩,
  ⟨4953862,5163991⟩,
  ⟨4953243,5163394⟩,
  ⟨4952625,5162799⟩,
  ⟨4952008,5162204⟩,
  ⟨4951391,5161611⟩,
  ⟨4950776,5161018⟩,
  ⟨4950162,5160426⟩,
  ⟨4949548,5159835⟩,
  ⟨4948936,5159245⟩,
  ⟨4948324,5158656⟩,
  ⟨4947713,5158067⟩,
  ⟨4947103,5157479⟩,
  ⟨4946494,5156893⟩
]

theorem screenB536700Block00608_00640 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00608 screenB536700Boundary00640 screenB536700Rows00608_00640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 608 screenB536700Rows00608_00640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows00640_00672 : List CellEndpoint := [
  ⟨4945886,5156307⟩,
  ⟨4945279,5155722⟩,
  ⟨4944672,5155138⟩,
  ⟨4944067,5154554⟩,
  ⟨4943462,5153972⟩,
  ⟨4942858,5153390⟩,
  ⟨4942255,5152809⟩,
  ⟨4941653,5152230⟩,
  ⟨4941052,5151650⟩,
  ⟨4940452,5151072⟩,
  ⟨4939852,5150495⟩,
  ⟨4939254,5149918⟩,
  ⟨4938656,5149342⟩,
  ⟨4938059,5148767⟩,
  ⟨4937463,5148193⟩,
  ⟨4936868,5147620⟩,
  ⟨4936273,5147047⟩,
  ⟨4935680,5146475⟩,
  ⟨4935087,5145905⟩,
  ⟨4934495,5145334⟩,
  ⟨4933904,5144765⟩,
  ⟨4933314,5144197⟩,
  ⟨4932724,5143629⟩,
  ⟨4932136,5143062⟩,
  ⟨4931548,5142496⟩,
  ⟨4930961,5141931⟩,
  ⟨4930375,5141366⟩,
  ⟨4929789,5140802⟩,
  ⟨4929205,5140239⟩,
  ⟨4928621,5139677⟩,
  ⟨4928038,5139116⟩,
  ⟨4927456,5138555⟩
]

theorem screenB536700Block00640_00672 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00640 screenB536700Boundary00672 screenB536700Rows00640_00672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 640 screenB536700Rows00640_00672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows00672_00704 : List CellEndpoint := [
  ⟨4926875,5137996⟩,
  ⟨4926294,5137437⟩,
  ⟨4925715,5136878⟩,
  ⟨4925136,5136321⟩,
  ⟨4924558,5135764⟩,
  ⟨4923980,5135208⟩,
  ⟨4923404,5134653⟩,
  ⟨4922828,5134098⟩,
  ⟨4922253,5133545⟩,
  ⟨4921679,5132992⟩,
  ⟨4921106,5132440⟩,
  ⟨4920533,5131888⟩,
  ⟨4919961,5131338⟩,
  ⟨4919390,5130788⟩,
  ⟨4918820,5130239⟩,
  ⟨4918250,5129690⟩,
  ⟨4917681,5129142⟩,
  ⟨4917113,5128596⟩,
  ⟨4916546,5128049⟩,
  ⟨4915980,5127504⟩,
  ⟨4915414,5126959⟩,
  ⟨4914849,5126415⟩,
  ⟨4914285,5125872⟩,
  ⟨4913721,5125329⟩,
  ⟨4913158,5124788⟩,
  ⟨4912596,5124247⟩,
  ⟨4912035,5123706⟩,
  ⟨4911475,5123167⟩,
  ⟨4910915,5122628⟩,
  ⟨4910356,5122089⟩,
  ⟨4909798,5121552⟩,
  ⟨4909240,5121015⟩
]

theorem screenB536700Block00672_00704 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00672 screenB536700Boundary00704 screenB536700Rows00672_00704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 672 screenB536700Rows00672_00704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows00704_00736 : List CellEndpoint := [
  ⟨4908683,5120479⟩,
  ⟨4908127,5119944⟩,
  ⟨4907572,5119409⟩,
  ⟨4907017,5118875⟩,
  ⟨4906463,5118342⟩,
  ⟨4905910,5117809⟩,
  ⟨4905358,5117278⟩,
  ⟨4904806,5116746⟩,
  ⟨4904255,5116216⟩,
  ⟨4903705,5115686⟩,
  ⟨4903155,5115157⟩,
  ⟨4902606,5114629⟩,
  ⟨4902058,5114101⟩,
  ⟨4901511,5113574⟩,
  ⟨4900964,5113048⟩,
  ⟨4900418,5112522⟩,
  ⟨4899872,5111997⟩,
  ⟨4899328,5111473⟩,
  ⟨4898784,5110949⟩,
  ⟨4898240,5110426⟩,
  ⟨4897698,5109904⟩,
  ⟨4897156,5109383⟩,
  ⟨4896615,5108862⟩,
  ⟨4896074,5108341⟩,
  ⟨4895535,5107822⟩,
  ⟨4894995,5107303⟩,
  ⟨4894457,5106785⟩,
  ⟨4893919,5106267⟩,
  ⟨4893382,5105750⟩,
  ⟨4892846,5105234⟩,
  ⟨4892310,5104718⟩,
  ⟨4891775,5104203⟩
]

theorem screenB536700Block00704_00736 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00704 screenB536700Boundary00736 screenB536700Rows00704_00736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 704 screenB536700Rows00704_00736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows00736_00768 : List CellEndpoint := [
  ⟨4891241,5103689⟩,
  ⟨4890707,5103175⟩,
  ⟨4890174,5102662⟩,
  ⟨4889641,5102150⟩,
  ⟨4889110,5101638⟩,
  ⟨4888579,5101127⟩,
  ⟨4888048,5100617⟩,
  ⟨4887518,5100107⟩,
  ⟨4886989,5099598⟩,
  ⟨4886461,5099089⟩,
  ⟨4885933,5098581⟩,
  ⟨4885406,5098074⟩,
  ⟨4884880,5097567⟩,
  ⟨4884354,5097061⟩,
  ⟨4883829,5096556⟩,
  ⟨4883304,5096051⟩,
  ⟨4882780,5095547⟩,
  ⟨4882257,5095044⟩,
  ⟨4881735,5094541⟩,
  ⟨4881213,5094039⟩,
  ⟨4880691,5093537⟩,
  ⟨4880171,5093036⟩,
  ⟨4879651,5092536⟩,
  ⟨4879131,5092036⟩,
  ⟨4878612,5091537⟩,
  ⟨4878094,5091038⟩,
  ⟨4877577,5090540⟩,
  ⟨4877060,5090043⟩,
  ⟨4876544,5089546⟩,
  ⟨4876028,5089050⟩,
  ⟨4875513,5088554⟩,
  ⟨4874999,5088059⟩
]

theorem screenB536700Block00736_00768 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00736 screenB536700Boundary00768 screenB536700Rows00736_00768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 736 screenB536700Rows00736_00768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows00768_00800 : List CellEndpoint := [
  ⟨4874485,5087565⟩,
  ⟨4873972,5087071⟩,
  ⟨4873459,5086578⟩,
  ⟨4872947,5086086⟩,
  ⟨4872436,5085594⟩,
  ⟨4871925,5085102⟩,
  ⟨4871415,5084612⟩,
  ⟨4870906,5084121⟩,
  ⟨4870397,5083632⟩,
  ⟨4869888,5083143⟩,
  ⟨4869381,5082654⟩,
  ⟨4868874,5082167⟩,
  ⟨4868367,5081679⟩,
  ⟨4867861,5081193⟩,
  ⟨4867356,5080707⟩,
  ⟨4866851,5080221⟩,
  ⟨4866347,5079736⟩,
  ⟨4865844,5079252⟩,
  ⟨4865341,5078768⟩,
  ⟨4864839,5078285⟩,
  ⟨4864337,5077802⟩,
  ⟨4863836,5077320⟩,
  ⟨4863335,5076839⟩,
  ⟨4862835,5076358⟩,
  ⟨4862336,5075877⟩,
  ⟨4861837,5075397⟩,
  ⟨4861339,5074918⟩,
  ⟨4860841,5074439⟩,
  ⟨4860344,5073961⟩,
  ⟨4859848,5073484⟩,
  ⟨4859352,5073007⟩,
  ⟨4858857,5072530⟩
]

theorem screenB536700Block00768_00800 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00768 screenB536700Boundary00800 screenB536700Rows00768_00800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 768 screenB536700Rows00768_00800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows00800_00832 : List CellEndpoint := [
  ⟨4858362,5072054⟩,
  ⟨4857868,5071579⟩,
  ⟨4857374,5071104⟩,
  ⟨4856881,5070630⟩,
  ⟨4856389,5070156⟩,
  ⟨4855897,5069683⟩,
  ⟨4855405,5069211⟩,
  ⟨4854915,5068739⟩,
  ⟨4854424,5068267⟩,
  ⟨4853935,5067796⟩,
  ⟨4853446,5067326⟩,
  ⟨4852957,5066856⟩,
  ⟨4852469,5066386⟩,
  ⟨4851982,5065918⟩,
  ⟨4851495,5065449⟩,
  ⟨4851008,5064981⟩,
  ⟨4850523,5064514⟩,
  ⟨4850037,5064048⟩,
  ⟨4849553,5063581⟩,
  ⟨4849068,5063116⟩,
  ⟨4848585,5062651⟩,
  ⟨4848102,5062186⟩,
  ⟨4847619,5061722⟩,
  ⟨4847137,5061259⟩,
  ⟨4846656,5060796⟩,
  ⟨4846175,5060333⟩,
  ⟨4845695,5059871⟩,
  ⟨4845215,5059410⟩,
  ⟨4844736,5058949⟩,
  ⟨4844257,5058488⟩,
  ⟨4843779,5058029⟩,
  ⟨4843301,5057569⟩
]

theorem screenB536700Block00800_00832 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00800 screenB536700Boundary00832 screenB536700Rows00800_00832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 800 screenB536700Rows00800_00832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows00832_00864 : List CellEndpoint := [
  ⟨4842824,5057110⟩,
  ⟨4842347,5056652⟩,
  ⟨4841871,5056194⟩,
  ⟨4841395,5055737⟩,
  ⟨4840920,5055280⟩,
  ⟨4840446,5054824⟩,
  ⟨4839972,5054368⟩,
  ⟨4839498,5053913⟩,
  ⟨4839025,5053458⟩,
  ⟨4838553,5053004⟩,
  ⟨4838081,5052550⟩,
  ⟨4837610,5052097⟩,
  ⟨4837139,5051644⟩,
  ⟨4836668,5051191⟩,
  ⟨4836198,5050740⟩,
  ⟨4835729,5050288⟩,
  ⟨4835260,5049838⟩,
  ⟨4834792,5049387⟩,
  ⟨4834324,5048937⟩,
  ⟨4833857,5048488⟩,
  ⟨4833390,5048039⟩,
  ⟨4832924,5047591⟩,
  ⟨4832458,5047143⟩,
  ⟨4831993,5046696⟩,
  ⟨4831528,5046249⟩,
  ⟨4831064,5045803⟩,
  ⟨4830600,5045357⟩,
  ⟨4830136,5044911⟩,
  ⟨4829674,5044466⟩,
  ⟨4829211,5044022⟩,
  ⟨4828750,5043578⟩,
  ⟨4828288,5043134⟩
]

theorem screenB536700Block00832_00864 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00832 screenB536700Boundary00864 screenB536700Rows00832_00864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 832 screenB536700Rows00832_00864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows00864_00896 : List CellEndpoint := [
  ⟨4827827,5042691⟩,
  ⟨4827367,5042249⟩,
  ⟨4826907,5041807⟩,
  ⟨4826448,5041365⟩,
  ⟨4825989,5040924⟩,
  ⟨4825531,5040483⟩,
  ⟨4825073,5040043⟩,
  ⟨4824615,5039603⟩,
  ⟨4824158,5039164⟩,
  ⟨4823702,5038725⟩,
  ⟨4823246,5038287⟩,
  ⟨4822791,5037849⟩,
  ⟨4822336,5037412⟩,
  ⟨4821881,5036975⟩,
  ⟨4821427,5036538⟩,
  ⟨4820974,5036102⟩,
  ⟨4820520,5035667⟩,
  ⟨4820068,5035232⟩,
  ⟨4819616,5034797⟩,
  ⟨4819164,5034363⟩,
  ⟨4818713,5033929⟩,
  ⟨4818262,5033496⟩,
  ⟨4817812,5033063⟩,
  ⟨4817362,5032631⟩,
  ⟨4816913,5032199⟩,
  ⟨4816464,5031768⟩,
  ⟨4816016,5031337⟩,
  ⟨4815568,5030906⟩,
  ⟨4815120,5030476⟩,
  ⟨4814673,5030046⟩,
  ⟨4814227,5029617⟩,
  ⟨4813781,5029188⟩
]

theorem screenB536700Block00864_00896 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00864 screenB536700Boundary00896 screenB536700Rows00864_00896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 864 screenB536700Rows00864_00896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows00896_00928 : List CellEndpoint := [
  ⟨4813335,5028760⟩,
  ⟨4812890,5028332⟩,
  ⟨4812445,5027905⟩,
  ⟨4812001,5027478⟩,
  ⟨4811557,5027051⟩,
  ⟨4811114,5026625⟩,
  ⟨4810671,5026200⟩,
  ⟨4810228,5025774⟩,
  ⟨4809786,5025350⟩,
  ⟨4809345,5024925⟩,
  ⟨4808904,5024501⟩,
  ⟨4808463,5024078⟩,
  ⟨4808023,5023655⟩,
  ⟨4807583,5023232⟩,
  ⟨4807144,5022810⟩,
  ⟨4806705,5022388⟩,
  ⟨4806267,5021967⟩,
  ⟨4805829,5021546⟩,
  ⟨4805391,5021126⟩,
  ⟨4804954,5020706⟩,
  ⟨4804518,5020286⟩,
  ⟨4804081,5019867⟩,
  ⟨4803646,5019448⟩,
  ⟨4803210,5019030⟩,
  ⟨4802775,5018612⟩,
  ⟨4802341,5018194⟩,
  ⟨4801907,5017777⟩,
  ⟨4801473,5017361⟩,
  ⟨4801040,5016944⟩,
  ⟨4800608,5016529⟩,
  ⟨4800175,5016113⟩,
  ⟨4799743,5015698⟩
]

theorem screenB536700Block00896_00928 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00896 screenB536700Boundary00928 screenB536700Rows00896_00928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 896 screenB536700Rows00896_00928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows00928_00960 : List CellEndpoint := [
  ⟨4799312,5015284⟩,
  ⟨4798881,5014870⟩,
  ⟨4798450,5014456⟩,
  ⟨4798020,5014043⟩,
  ⟨4797591,5013630⟩,
  ⟨4797161,5013217⟩,
  ⟨4796732,5012805⟩,
  ⟨4796304,5012393⟩,
  ⟨4795876,5011982⟩,
  ⟨4795448,5011571⟩,
  ⟨4795021,5011161⟩,
  ⟨4794594,5010751⟩,
  ⟨4794168,5010341⟩,
  ⟨4793742,5009932⟩,
  ⟨4793317,5009523⟩,
  ⟨4792892,5009115⟩,
  ⟨4792467,5008707⟩,
  ⟨4792043,5008299⟩,
  ⟨4791619,5007892⟩,
  ⟨4791195,5007485⟩,
  ⟨4790772,5007078⟩,
  ⟨4790350,5006672⟩,
  ⟨4789928,5006267⟩,
  ⟨4789506,5005862⟩,
  ⟨4789084,5005457⟩,
  ⟨4788663,5005052⟩,
  ⟨4788243,5004648⟩,
  ⟨4787823,5004245⟩,
  ⟨4787403,5003841⟩,
  ⟨4786984,5003438⟩,
  ⟨4786565,5003036⟩,
  ⟨4786146,5002634⟩
]

theorem screenB536700Block00928_00960 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00928 screenB536700Boundary00960 screenB536700Rows00928_00960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 928 screenB536700Rows00928_00960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows00960_00992 : List CellEndpoint := [
  ⟨4785728,5002232⟩,
  ⟨4785310,5001831⟩,
  ⟨4784893,5001430⟩,
  ⟨4784476,5001029⟩,
  ⟨4784059,5000629⟩,
  ⟨4783643,5000229⟩,
  ⟨4783227,4999830⟩,
  ⟨4782812,4999431⟩,
  ⟨4782397,4999032⟩,
  ⟨4781983,4998634⟩,
  ⟨4781568,4998236⟩,
  ⟨4781155,4997839⟩,
  ⟨4780741,4997442⟩,
  ⟨4780328,4997045⟩,
  ⟨4779916,4996649⟩,
  ⟨4779503,4996253⟩,
  ⟨4779092,4995857⟩,
  ⟨4778680,4995462⟩,
  ⟨4778269,4995067⟩,
  ⟨4777858,4994672⟩,
  ⟨4777448,4994278⟩,
  ⟨4777038,4993885⟩,
  ⟨4776629,4993491⟩,
  ⟨4776220,4993098⟩,
  ⟨4775811,4992706⟩,
  ⟨4775402,4992313⟩,
  ⟨4774995,4991922⟩,
  ⟨4774587,4991530⟩,
  ⟨4774180,4991139⟩,
  ⟨4773773,4990748⟩,
  ⟨4773366,4990358⟩,
  ⟨4772960,4989968⟩
]

theorem screenB536700Block00960_00992 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00960 screenB536700Boundary00992 screenB536700Rows00960_00992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 960 screenB536700Rows00960_00992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows00992_01024 : List CellEndpoint := [
  ⟨4772555,4989578⟩,
  ⟨4772149,4989189⟩,
  ⟨4771744,4988800⟩,
  ⟨4771340,4988411⟩,
  ⟨4770936,4988023⟩,
  ⟨4770532,4987635⟩,
  ⟨4770128,4987248⟩,
  ⟨4769725,4986861⟩,
  ⟨4769322,4986474⟩,
  ⟨4768920,4986087⟩,
  ⟨4768518,4985701⟩,
  ⟨4768117,4985316⟩,
  ⟨4767715,4984930⟩,
  ⟨4767314,4984545⟩,
  ⟨4766914,4984161⟩,
  ⟨4766514,4983776⟩,
  ⟨4766114,4983393⟩,
  ⟨4765715,4983009⟩,
  ⟨4765316,4982626⟩,
  ⟨4764917,4982243⟩,
  ⟨4764519,4981860⟩,
  ⟨4764121,4981478⟩,
  ⟨4763723,4981096⟩,
  ⟨4763326,4980715⟩,
  ⟨4762929,4980334⟩,
  ⟨4762533,4979953⟩,
  ⟨4762136,4979573⟩,
  ⟨4761741,4979193⟩,
  ⟨4761345,4978813⟩,
  ⟨4760950,4978433⟩,
  ⟨4760555,4978054⟩,
  ⟨4760161,4977676⟩
]

theorem screenB536700Block00992_01024 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00992 screenB536700Boundary01024 screenB536700Rows00992_01024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 992 screenB536700Rows00992_01024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows00000_00064 : List CellEndpoint := screenB536700Rows00000_00032++screenB536700Rows00032_00064
theorem screenB536700Block00000_00064 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00000 screenB536700Boundary00064 screenB536700Rows00000_00064 :=
  screenB536700Block00000_00032.append screenB536700Block00032_00064

def screenB536700Rows00064_00128 : List CellEndpoint := screenB536700Rows00064_00096++screenB536700Rows00096_00128
theorem screenB536700Block00064_00128 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00064 screenB536700Boundary00128 screenB536700Rows00064_00128 :=
  screenB536700Block00064_00096.append screenB536700Block00096_00128

def screenB536700Rows00000_00128 : List CellEndpoint := screenB536700Rows00000_00064++screenB536700Rows00064_00128
theorem screenB536700Block00000_00128 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00000 screenB536700Boundary00128 screenB536700Rows00000_00128 :=
  screenB536700Block00000_00064.append screenB536700Block00064_00128

def screenB536700Rows00128_00192 : List CellEndpoint := screenB536700Rows00128_00160++screenB536700Rows00160_00192
theorem screenB536700Block00128_00192 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00128 screenB536700Boundary00192 screenB536700Rows00128_00192 :=
  screenB536700Block00128_00160.append screenB536700Block00160_00192

def screenB536700Rows00192_00256 : List CellEndpoint := screenB536700Rows00192_00224++screenB536700Rows00224_00256
theorem screenB536700Block00192_00256 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00192 screenB536700Boundary00256 screenB536700Rows00192_00256 :=
  screenB536700Block00192_00224.append screenB536700Block00224_00256

def screenB536700Rows00128_00256 : List CellEndpoint := screenB536700Rows00128_00192++screenB536700Rows00192_00256
theorem screenB536700Block00128_00256 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00128 screenB536700Boundary00256 screenB536700Rows00128_00256 :=
  screenB536700Block00128_00192.append screenB536700Block00192_00256

def screenB536700Rows00000_00256 : List CellEndpoint := screenB536700Rows00000_00128++screenB536700Rows00128_00256
theorem screenB536700Block00000_00256 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00000 screenB536700Boundary00256 screenB536700Rows00000_00256 :=
  screenB536700Block00000_00128.append screenB536700Block00128_00256

def screenB536700Rows00256_00320 : List CellEndpoint := screenB536700Rows00256_00288++screenB536700Rows00288_00320
theorem screenB536700Block00256_00320 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00256 screenB536700Boundary00320 screenB536700Rows00256_00320 :=
  screenB536700Block00256_00288.append screenB536700Block00288_00320

def screenB536700Rows00320_00384 : List CellEndpoint := screenB536700Rows00320_00352++screenB536700Rows00352_00384
theorem screenB536700Block00320_00384 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00320 screenB536700Boundary00384 screenB536700Rows00320_00384 :=
  screenB536700Block00320_00352.append screenB536700Block00352_00384

def screenB536700Rows00256_00384 : List CellEndpoint := screenB536700Rows00256_00320++screenB536700Rows00320_00384
theorem screenB536700Block00256_00384 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00256 screenB536700Boundary00384 screenB536700Rows00256_00384 :=
  screenB536700Block00256_00320.append screenB536700Block00320_00384

def screenB536700Rows00384_00448 : List CellEndpoint := screenB536700Rows00384_00416++screenB536700Rows00416_00448
theorem screenB536700Block00384_00448 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00384 screenB536700Boundary00448 screenB536700Rows00384_00448 :=
  screenB536700Block00384_00416.append screenB536700Block00416_00448

def screenB536700Rows00448_00512 : List CellEndpoint := screenB536700Rows00448_00480++screenB536700Rows00480_00512
theorem screenB536700Block00448_00512 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00448 screenB536700Boundary00512 screenB536700Rows00448_00512 :=
  screenB536700Block00448_00480.append screenB536700Block00480_00512

def screenB536700Rows00384_00512 : List CellEndpoint := screenB536700Rows00384_00448++screenB536700Rows00448_00512
theorem screenB536700Block00384_00512 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00384 screenB536700Boundary00512 screenB536700Rows00384_00512 :=
  screenB536700Block00384_00448.append screenB536700Block00448_00512

def screenB536700Rows00256_00512 : List CellEndpoint := screenB536700Rows00256_00384++screenB536700Rows00384_00512
theorem screenB536700Block00256_00512 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00256 screenB536700Boundary00512 screenB536700Rows00256_00512 :=
  screenB536700Block00256_00384.append screenB536700Block00384_00512

def screenB536700Rows00000_00512 : List CellEndpoint := screenB536700Rows00000_00256++screenB536700Rows00256_00512
theorem screenB536700Block00000_00512 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00000 screenB536700Boundary00512 screenB536700Rows00000_00512 :=
  screenB536700Block00000_00256.append screenB536700Block00256_00512

def screenB536700Rows00512_00576 : List CellEndpoint := screenB536700Rows00512_00544++screenB536700Rows00544_00576
theorem screenB536700Block00512_00576 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00512 screenB536700Boundary00576 screenB536700Rows00512_00576 :=
  screenB536700Block00512_00544.append screenB536700Block00544_00576

def screenB536700Rows00576_00640 : List CellEndpoint := screenB536700Rows00576_00608++screenB536700Rows00608_00640
theorem screenB536700Block00576_00640 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00576 screenB536700Boundary00640 screenB536700Rows00576_00640 :=
  screenB536700Block00576_00608.append screenB536700Block00608_00640

def screenB536700Rows00512_00640 : List CellEndpoint := screenB536700Rows00512_00576++screenB536700Rows00576_00640
theorem screenB536700Block00512_00640 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00512 screenB536700Boundary00640 screenB536700Rows00512_00640 :=
  screenB536700Block00512_00576.append screenB536700Block00576_00640

def screenB536700Rows00640_00704 : List CellEndpoint := screenB536700Rows00640_00672++screenB536700Rows00672_00704
theorem screenB536700Block00640_00704 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00640 screenB536700Boundary00704 screenB536700Rows00640_00704 :=
  screenB536700Block00640_00672.append screenB536700Block00672_00704

def screenB536700Rows00704_00768 : List CellEndpoint := screenB536700Rows00704_00736++screenB536700Rows00736_00768
theorem screenB536700Block00704_00768 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00704 screenB536700Boundary00768 screenB536700Rows00704_00768 :=
  screenB536700Block00704_00736.append screenB536700Block00736_00768

def screenB536700Rows00640_00768 : List CellEndpoint := screenB536700Rows00640_00704++screenB536700Rows00704_00768
theorem screenB536700Block00640_00768 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00640 screenB536700Boundary00768 screenB536700Rows00640_00768 :=
  screenB536700Block00640_00704.append screenB536700Block00704_00768

def screenB536700Rows00512_00768 : List CellEndpoint := screenB536700Rows00512_00640++screenB536700Rows00640_00768
theorem screenB536700Block00512_00768 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00512 screenB536700Boundary00768 screenB536700Rows00512_00768 :=
  screenB536700Block00512_00640.append screenB536700Block00640_00768

def screenB536700Rows00768_00832 : List CellEndpoint := screenB536700Rows00768_00800++screenB536700Rows00800_00832
theorem screenB536700Block00768_00832 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00768 screenB536700Boundary00832 screenB536700Rows00768_00832 :=
  screenB536700Block00768_00800.append screenB536700Block00800_00832

def screenB536700Rows00832_00896 : List CellEndpoint := screenB536700Rows00832_00864++screenB536700Rows00864_00896
theorem screenB536700Block00832_00896 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00832 screenB536700Boundary00896 screenB536700Rows00832_00896 :=
  screenB536700Block00832_00864.append screenB536700Block00864_00896

def screenB536700Rows00768_00896 : List CellEndpoint := screenB536700Rows00768_00832++screenB536700Rows00832_00896
theorem screenB536700Block00768_00896 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00768 screenB536700Boundary00896 screenB536700Rows00768_00896 :=
  screenB536700Block00768_00832.append screenB536700Block00832_00896

def screenB536700Rows00896_00960 : List CellEndpoint := screenB536700Rows00896_00928++screenB536700Rows00928_00960
theorem screenB536700Block00896_00960 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00896 screenB536700Boundary00960 screenB536700Rows00896_00960 :=
  screenB536700Block00896_00928.append screenB536700Block00928_00960

def screenB536700Rows00960_01024 : List CellEndpoint := screenB536700Rows00960_00992++screenB536700Rows00992_01024
theorem screenB536700Block00960_01024 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00960 screenB536700Boundary01024 screenB536700Rows00960_01024 :=
  screenB536700Block00960_00992.append screenB536700Block00992_01024

def screenB536700Rows00896_01024 : List CellEndpoint := screenB536700Rows00896_00960++screenB536700Rows00960_01024
theorem screenB536700Block00896_01024 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00896 screenB536700Boundary01024 screenB536700Rows00896_01024 :=
  screenB536700Block00896_00960.append screenB536700Block00960_01024

def screenB536700Rows00768_01024 : List CellEndpoint := screenB536700Rows00768_00896++screenB536700Rows00896_01024
theorem screenB536700Block00768_01024 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00768 screenB536700Boundary01024 screenB536700Rows00768_01024 :=
  screenB536700Block00768_00896.append screenB536700Block00896_01024

def screenB536700Rows00512_01024 : List CellEndpoint := screenB536700Rows00512_00768++screenB536700Rows00768_01024
theorem screenB536700Block00512_01024 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00512 screenB536700Boundary01024 screenB536700Rows00512_01024 :=
  screenB536700Block00512_00768.append screenB536700Block00768_01024

def screenB536700Rows00000_01024 : List CellEndpoint := screenB536700Rows00000_00512++screenB536700Rows00512_01024
theorem screenB536700Block00000_01024 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00000 screenB536700Boundary01024 screenB536700Rows00000_01024 :=
  screenB536700Block00000_00512.append screenB536700Block00512_01024

end V8.RealModel.ScreenGrid
