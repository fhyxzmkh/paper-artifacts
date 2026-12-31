import V8Math.ScreenB585100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB585100Rows00000_00032 : List CellEndpoint := [
  ⟨7057871,8000000⟩,
  ⟨6862577,7209020⟩,
  ⟨6745819,7017778⟩,
  ⟨6661788,6903545⟩,
  ⟨6595901,6821380⟩,
  ⟨6541595,6756988⟩,
  ⟨6495341,6703934⟩,
  ⟨6455017,6658761⟩,
  ⟨6419248,6619392⟩,
  ⟨6387089,6584479⟩,
  ⟨6357864,6553096⟩,
  ⟨6331071,6524583⟩,
  ⟨6306328,6498448⟩,
  ⟨6283337,6474317⟩,
  ⟨6261859,6451898⟩,
  ⟨6241705,6430959⟩,
  ⟨6222716,6411313⟩,
  ⟨6204762,6392806⟩,
  ⟨6187734,6375309⟩,
  ⟨6171537,6358717⟩,
  ⟨6156094,6342938⟩,
  ⟨6141334,6327893⟩,
  ⟨6127199,6313517⟩,
  ⟨6113637,6299751⟩,
  ⟨6100601,6286544⟩,
  ⟨6088051,6273851⟩,
  ⟨6075952,6261633⟩,
  ⟨6064272,6249854⟩,
  ⟨6052980,6238484⟩,
  ⟨6042053,6227494⟩,
  ⟨6031466,6216859⟩,
  ⟨6021198,6206556⟩
]

theorem screenB585100Block00000_00032 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00000 screenB585100Boundary00032 screenB585100Rows00000_00032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 0 screenB585100Rows00000_00032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows00032_00064 : List CellEndpoint := [
  ⟨6011231,6196565⟩,
  ⟨6001546,6186867⟩,
  ⟨5992127,6177444⟩,
  ⟨5982960,6168281⟩,
  ⟨5974032,6159364⟩,
  ⟨5965329,6150680⟩,
  ⟨5956841,6142216⟩,
  ⟨5948557,6133961⟩,
  ⟨5940467,6125905⟩,
  ⟨5932562,6118038⟩,
  ⟨5924833,6110351⟩,
  ⟨5917272,6102836⟩,
  ⟨5909873,6095486⟩,
  ⟨5902627,6088292⟩,
  ⟨5895530,6081249⟩,
  ⟨5888573,6074350⟩,
  ⟨5881753,6067589⟩,
  ⟨5875063,6060960⟩,
  ⟨5868499,6054459⟩,
  ⟨5862055,6048080⟩,
  ⟨5855728,6041818⟩,
  ⟨5849513,6035670⟩,
  ⟨5843405,6029631⟩,
  ⟨5837402,6023697⟩,
  ⟨5831499,6017865⟩,
  ⟨5825693,6012130⟩,
  ⟨5819981,6006490⟩,
  ⟨5814360,6000942⟩,
  ⟨5808827,5995482⟩,
  ⟨5803379,5990108⟩,
  ⟨5798014,5984817⟩,
  ⟨5792728,5979606⟩
]

theorem screenB585100Block00032_00064 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00032 screenB585100Boundary00064 screenB585100Rows00032_00064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 32 screenB585100Rows00032_00064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows00064_00096 : List CellEndpoint := [
  ⟨5787520,5974473⟩,
  ⟨5782387,5969416⟩,
  ⟨5777327,5964431⟩,
  ⟨5772338,5959518⟩,
  ⟨5767418,5954674⟩,
  ⟨5762564,5949897⟩,
  ⟨5757776,5945185⟩,
  ⟨5753051,5940536⟩,
  ⟨5748387,5935949⟩,
  ⟨5743784,5931422⟩,
  ⟨5739238,5926953⟩,
  ⟨5734750,5922542⟩,
  ⟨5730317,5918185⟩,
  ⟨5725938,5913883⟩,
  ⟨5721612,5909633⟩,
  ⟨5717337,5905434⟩,
  ⟨5713112,5901286⟩,
  ⟨5708936,5897186⟩,
  ⟨5704808,5893134⟩,
  ⟨5700727,5889128⟩,
  ⟨5696691,5885168⟩,
  ⟨5692700,5881253⟩,
  ⟨5688752,5877380⟩,
  ⟨5684847,5873550⟩,
  ⟨5680984,5869762⟩,
  ⟨5677161,5866014⟩,
  ⟨5673378,5862305⟩,
  ⟨5669634,5858636⟩,
  ⟨5665928,5855004⟩,
  ⟨5662260,5851409⟩,
  ⟨5658628,5847851⟩,
  ⟨5655032,5844329⟩
]

theorem screenB585100Block00064_00096 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00064 screenB585100Boundary00096 screenB585100Rows00064_00096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 64 screenB585100Rows00064_00096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows00096_00128 : List CellEndpoint := [
  ⟨5651471,5840841⟩,
  ⟨5647945,5837388⟩,
  ⟨5644452,5833968⟩,
  ⟨5640993,5830581⟩,
  ⟨5637566,5827226⟩,
  ⟨5634170,5823903⟩,
  ⟨5630806,5820611⟩,
  ⟨5627473,5817349⟩,
  ⟨5624170,5814117⟩,
  ⟨5620896,5810914⟩,
  ⟨5617651,5807740⟩,
  ⟨5614434,5804594⟩,
  ⟨5611246,5801476⟩,
  ⟨5608085,5798385⟩,
  ⟨5604951,5795320⟩,
  ⟨5601843,5792282⟩,
  ⟨5598761,5789269⟩,
  ⟨5595705,5786282⟩,
  ⟨5592674,5783320⟩,
  ⟨5589668,5780382⟩,
  ⟨5586686,5777469⟩,
  ⟨5583728,5774578⟩,
  ⟨5580794,5771712⟩,
  ⟨5577882,5768868⟩,
  ⟨5574994,5766046⟩,
  ⟨5572127,5763247⟩,
  ⟨5569283,5760469⟩,
  ⟨5566460,5757713⟩,
  ⟨5563659,5754978⟩,
  ⟨5560879,5752263⟩,
  ⟨5558119,5749569⟩,
  ⟨5555380,5746895⟩
]

theorem screenB585100Block00096_00128 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00096 screenB585100Boundary00128 screenB585100Rows00096_00128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 96 screenB585100Rows00096_00128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows00128_00160 : List CellEndpoint := [
  ⟨5552661,5744241⟩,
  ⟨5549961,5741607⟩,
  ⟨5547282,5738992⟩,
  ⟨5544621,5736395⟩,
  ⟨5541979,5733817⟩,
  ⟨5539356,5731258⟩,
  ⟨5536751,5728717⟩,
  ⟨5534164,5726193⟩,
  ⟨5531595,5723687⟩,
  ⟨5529043,5721199⟩,
  ⟨5526509,5718728⟩,
  ⟨5523992,5716273⟩,
  ⟨5521492,5713835⟩,
  ⟨5519008,5711413⟩,
  ⟨5516541,5709008⟩,
  ⟨5514090,5706618⟩,
  ⟨5511655,5704245⟩,
  ⟨5509236,5701886⟩,
  ⟨5506832,5699543⟩,
  ⟨5504443,5697215⟩,
  ⟨5502070,5694902⟩,
  ⟨5499712,5692604⟩,
  ⟨5497368,5690320⟩,
  ⟨5495039,5688051⟩,
  ⟨5492724,5685795⟩,
  ⟨5490423,5683554⟩,
  ⟨5488136,5681326⟩,
  ⟨5485863,5679112⟩,
  ⟨5483604,5676911⟩,
  ⟨5481358,5674724⟩,
  ⟨5479126,5672550⟩,
  ⟨5476907,5670388⟩
]

theorem screenB585100Block00128_00160 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00128 screenB585100Boundary00160 screenB585100Rows00128_00160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 128 screenB585100Rows00128_00160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows00160_00192 : List CellEndpoint := [
  ⟨5474700,5668240⟩,
  ⟨5472507,5666104⟩,
  ⟨5470326,5663981⟩,
  ⟨5468158,5661869⟩,
  ⟨5466002,5659770⟩,
  ⟨5463858,5657683⟩,
  ⟨5461726,5655608⟩,
  ⟨5459607,5653545⟩,
  ⟨5457499,5651493⟩,
  ⟨5455403,5649453⟩,
  ⟨5453318,5647424⟩,
  ⟨5451245,5645407⟩,
  ⟨5449183,5643400⟩,
  ⟨5447132,5641405⟩,
  ⟨5445093,5639420⟩,
  ⟨5443064,5637446⟩,
  ⟨5441046,5635482⟩,
  ⟨5439038,5633529⟩,
  ⟨5437042,5631587⟩,
  ⟨5435055,5629655⟩,
  ⟨5433079,5627732⟩,
  ⟨5431113,5625820⟩,
  ⟨5429158,5623918⟩,
  ⟨5427212,5622026⟩,
  ⟨5425276,5620143⟩,
  ⟨5423350,5618270⟩,
  ⟨5421434,5616406⟩,
  ⟨5419527,5614552⟩,
  ⟨5417630,5612707⟩,
  ⟨5415742,5610872⟩,
  ⟨5413863,5609045⟩,
  ⟨5411994,5607228⟩
]

theorem screenB585100Block00160_00192 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00160 screenB585100Boundary00192 screenB585100Rows00160_00192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 160 screenB585100Rows00160_00192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows00192_00224 : List CellEndpoint := [
  ⟨5410133,5605419⟩,
  ⟨5408282,5603620⟩,
  ⟨5406440,5601829⟩,
  ⟨5404606,5600046⟩,
  ⟨5402782,5598273⟩,
  ⟨5400966,5596508⟩,
  ⟨5399158,5594751⟩,
  ⟨5397359,5593002⟩,
  ⟨5395568,5591262⟩,
  ⟨5393786,5589530⟩,
  ⟨5392012,5587806⟩,
  ⟨5390246,5586090⟩,
  ⟨5388489,5584383⟩,
  ⟨5386739,5582682⟩,
  ⟨5384997,5580990⟩,
  ⟨5383263,5579306⟩,
  ⟨5381537,5577629⟩,
  ⟨5379819,5575959⟩,
  ⟨5378108,5574297⟩,
  ⟨5376405,5572643⟩,
  ⟨5374709,5570996⟩,
  ⟨5373021,5569356⟩,
  ⟨5371340,5567724⟩,
  ⟨5369666,5566098⟩,
  ⟨5368000,5564480⟩,
  ⟨5366341,5562869⟩,
  ⟨5364689,5561264⟩,
  ⟨5363044,5559667⟩,
  ⟨5361406,5558076⟩,
  ⟨5359775,5556493⟩,
  ⟨5358151,5554916⟩,
  ⟨5356533,5553345⟩
]

theorem screenB585100Block00192_00224 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00192 screenB585100Boundary00224 screenB585100Rows00192_00224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 192 screenB585100Rows00192_00224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows00224_00256 : List CellEndpoint := [
  ⟨5354923,5551781⟩,
  ⟨5353319,5550224⟩,
  ⟨5351722,5548674⟩,
  ⟨5350131,5547129⟩,
  ⟨5348547,5545591⟩,
  ⟨5346969,5544060⟩,
  ⟨5345398,5542535⟩,
  ⟨5343833,5541016⟩,
  ⟨5342274,5539503⟩,
  ⟨5340722,5537996⟩,
  ⟨5339175,5536495⟩,
  ⟨5337635,5535001⟩,
  ⟨5336101,5533512⟩,
  ⟨5334574,5532029⟩,
  ⟨5333052,5530552⟩,
  ⟨5331536,5529081⟩,
  ⟨5330026,5527616⟩,
  ⟨5328521,5526156⟩,
  ⟨5327023,5524702⟩,
  ⟨5325530,5523254⟩,
  ⟨5324043,5521811⟩,
  ⟨5322562,5520374⟩,
  ⟨5321086,5518943⟩,
  ⟨5319616,5517517⟩,
  ⟨5318152,5516096⟩,
  ⟨5316693,5514680⟩,
  ⟨5315239,5513270⟩,
  ⟨5313791,5511866⟩,
  ⟨5312348,5510466⟩,
  ⟨5310911,5509072⟩,
  ⟨5309479,5507683⟩,
  ⟨5308052,5506299⟩
]

theorem screenB585100Block00224_00256 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00224 screenB585100Boundary00256 screenB585100Rows00224_00256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 224 screenB585100Rows00224_00256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows00256_00288 : List CellEndpoint := [
  ⟨5306630,5504920⟩,
  ⟨5305213,5503546⟩,
  ⟨5303802,5502177⟩,
  ⟨5302395,5500813⟩,
  ⟨5300994,5499454⟩,
  ⟨5299598,5498100⟩,
  ⟨5298206,5496751⟩,
  ⟨5296820,5495407⟩,
  ⟨5295439,5494067⟩,
  ⟨5294062,5492733⟩,
  ⟨5292690,5491403⟩,
  ⟨5291323,5490077⟩,
  ⟨5289961,5488757⟩,
  ⟨5288603,5487441⟩,
  ⟨5287251,5486129⟩,
  ⟨5285902,5484822⟩,
  ⟨5284559,5483520⟩,
  ⟨5283220,5482222⟩,
  ⟨5281886,5480928⟩,
  ⟨5280556,5479639⟩,
  ⟨5279230,5478355⟩,
  ⟨5277910,5477074⟩,
  ⟨5276593,5475798⟩,
  ⟨5275281,5474527⟩,
  ⟨5273973,5473259⟩,
  ⟨5272670,5471996⟩,
  ⟨5271371,5470737⟩,
  ⟨5270076,5469483⟩,
  ⟨5268786,5468232⟩,
  ⟨5267500,5466986⟩,
  ⟨5266218,5465743⟩,
  ⟨5264940,5464505⟩
]

theorem screenB585100Block00256_00288 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00256 screenB585100Boundary00288 screenB585100Rows00256_00288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 256 screenB585100Rows00256_00288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows00288_00320 : List CellEndpoint := [
  ⟨5263666,5463271⟩,
  ⟨5262396,5462040⟩,
  ⟨5261131,5460814⟩,
  ⟨5259869,5459592⟩,
  ⟨5258612,5458374⟩,
  ⟨5257358,5457159⟩,
  ⟨5256109,5455949⟩,
  ⟨5254863,5454742⟩,
  ⟨5253622,5453539⟩,
  ⟨5252384,5452340⟩,
  ⟨5251150,5451145⟩,
  ⟨5249920,5449953⟩,
  ⟨5248694,5448766⟩,
  ⟨5247472,5447582⟩,
  ⟨5246253,5446401⟩,
  ⟨5245038,5445225⟩,
  ⟨5243827,5444051⟩,
  ⟨5242620,5442882⟩,
  ⟨5241416,5441716⟩,
  ⟨5240216,5440554⟩,
  ⟨5239019,5439395⟩,
  ⟨5237827,5438240⟩,
  ⟨5236637,5437088⟩,
  ⟨5235452,5435940⟩,
  ⟨5234270,5434795⟩,
  ⟨5233091,5433654⟩,
  ⟨5231916,5432516⟩,
  ⟨5230744,5431381⟩,
  ⟨5229576,5430250⟩,
  ⟨5228411,5429123⟩,
  ⟨5227250,5427998⟩,
  ⟨5226092,5426877⟩
]

theorem screenB585100Block00288_00320 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00288 screenB585100Boundary00320 screenB585100Rows00288_00320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 288 screenB585100Rows00288_00320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows00320_00352 : List CellEndpoint := [
  ⟨5224938,5425759⟩,
  ⟨5223786,5424644⟩,
  ⟨5222639,5423533⟩,
  ⟨5221494,5422425⟩,
  ⟨5220353,5421320⟩,
  ⟨5219215,5420218⟩,
  ⟨5218080,5419120⟩,
  ⟨5216948,5418025⟩,
  ⟨5215820,5416932⟩,
  ⟨5214695,5415843⟩,
  ⟨5213573,5414757⟩,
  ⟨5212454,5413674⟩,
  ⟨5211339,5412594⟩,
  ⟨5210226,5411518⟩,
  ⟨5209117,5410444⟩,
  ⟨5208011,5409373⟩,
  ⟨5206907,5408305⟩,
  ⟨5205807,5407240⟩,
  ⟨5204710,5406179⟩,
  ⟨5203616,5405120⟩,
  ⟨5202525,5404064⟩,
  ⟨5201437,5403011⟩,
  ⟨5200352,5401960⟩,
  ⟨5199269,5400913⟩,
  ⟨5198190,5399869⟩,
  ⟨5197114,5398827⟩,
  ⟨5196040,5397788⟩,
  ⟨5194970,5396752⟩,
  ⟨5193902,5395719⟩,
  ⟨5192837,5394689⟩,
  ⟨5191775,5393661⟩,
  ⟨5190716,5392636⟩
]

theorem screenB585100Block00320_00352 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00320 screenB585100Boundary00352 screenB585100Rows00320_00352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 320 screenB585100Rows00320_00352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows00352_00384 : List CellEndpoint := [
  ⟨5189659,5391614⟩,
  ⟨5188605,5390595⟩,
  ⟨5187555,5389578⟩,
  ⟨5186507,5388564⟩,
  ⟨5185461,5387552⟩,
  ⟨5184418,5386544⟩,
  ⟨5183379,5385538⟩,
  ⟨5182341,5384534⟩,
  ⟨5181307,5383533⟩,
  ⟨5180275,5382535⟩,
  ⟨5179246,5381540⟩,
  ⟨5178219,5380547⟩,
  ⟨5177195,5379556⟩,
  ⟨5176174,5378568⟩,
  ⟨5175155,5377583⟩,
  ⟨5174139,5376600⟩,
  ⟨5173125,5375619⟩,
  ⟨5172114,5374642⟩,
  ⟨5171106,5373666⟩,
  ⟨5170100,5372693⟩,
  ⟨5169096,5371723⟩,
  ⟨5168095,5370755⟩,
  ⟨5167097,5369789⟩,
  ⟨5166101,5368826⟩,
  ⟨5165107,5367865⟩,
  ⟨5164116,5366907⟩,
  ⟨5163128,5365950⟩,
  ⟨5162142,5364997⟩,
  ⟨5161158,5364045⟩,
  ⟨5160177,5363097⟩,
  ⟨5159198,5362150⟩,
  ⟨5158221,5361206⟩
]

theorem screenB585100Block00352_00384 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00352 screenB585100Boundary00384 screenB585100Rows00352_00384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 352 screenB585100Rows00352_00384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows00384_00416 : List CellEndpoint := [
  ⟨5157247,5360264⟩,
  ⟨5156275,5359324⟩,
  ⟨5155305,5358386⟩,
  ⟨5154338,5357451⟩,
  ⟨5153373,5356518⟩,
  ⟨5152411,5355588⟩,
  ⟨5151450,5354659⟩,
  ⟨5150492,5353733⟩,
  ⟨5149537,5352809⟩,
  ⟨5148583,5351887⟩,
  ⟨5147632,5350968⟩,
  ⟨5146683,5350050⟩,
  ⟨5145737,5349135⟩,
  ⟨5144792,5348222⟩,
  ⟨5143850,5347311⟩,
  ⟨5142910,5346402⟩,
  ⟨5141972,5345496⟩,
  ⟨5141036,5344591⟩,
  ⟨5140102,5343689⟩,
  ⟨5139171,5342788⟩,
  ⟨5138242,5341890⟩,
  ⟨5137315,5340994⟩,
  ⟨5136390,5340100⟩,
  ⟨5135467,5339208⟩,
  ⟨5134546,5338318⟩,
  ⟨5133627,5337430⟩,
  ⟨5132711,5336544⟩,
  ⟨5131796,5335660⟩,
  ⟨5130884,5334778⟩,
  ⟨5129973,5333899⟩,
  ⟨5129065,5333021⟩,
  ⟨5128159,5332145⟩
]

theorem screenB585100Block00384_00416 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00384 screenB585100Boundary00416 screenB585100Rows00384_00416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 384 screenB585100Rows00384_00416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows00416_00448 : List CellEndpoint := [
  ⟨5127254,5331271⟩,
  ⟨5126352,5330399⟩,
  ⟨5125452,5329529⟩,
  ⟨5124554,5328661⟩,
  ⟨5123657,5327795⟩,
  ⟨5122763,5326931⟩,
  ⟨5121871,5326068⟩,
  ⟨5120980,5325208⟩,
  ⟨5120092,5324349⟩,
  ⟨5119205,5323493⟩,
  ⟨5118321,5322638⟩,
  ⟨5117438,5321785⟩,
  ⟨5116558,5320934⟩,
  ⟨5115679,5320085⟩,
  ⟨5114802,5319238⟩,
  ⟨5113927,5318393⟩,
  ⟨5113054,5317549⟩,
  ⟨5112183,5316707⟩,
  ⟨5111313,5315868⟩,
  ⟨5110446,5315029⟩,
  ⟨5109580,5314193⟩,
  ⟨5108716,5313359⟩,
  ⟨5107854,5312526⟩,
  ⟨5106994,5311695⟩,
  ⟨5106136,5310866⟩,
  ⟨5105279,5310038⟩,
  ⟨5104424,5309213⟩,
  ⟨5103572,5308389⟩,
  ⟨5102720,5307567⟩,
  ⟨5101871,5306746⟩,
  ⟨5101023,5305927⟩,
  ⟨5100178,5305110⟩
]

theorem screenB585100Block00416_00448 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00416 screenB585100Boundary00448 screenB585100Rows00416_00448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 416 screenB585100Rows00416_00448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows00448_00480 : List CellEndpoint := [
  ⟨5099334,5304295⟩,
  ⟨5098491,5303481⟩,
  ⟨5097651,5302670⟩,
  ⟨5096812,5301859⟩,
  ⟨5095975,5301051⟩,
  ⟨5095139,5300244⟩,
  ⟨5094305,5299439⟩,
  ⟨5093473,5298635⟩,
  ⟨5092643,5297833⟩,
  ⟨5091815,5297033⟩,
  ⟨5090988,5296234⟩,
  ⟨5090162,5295437⟩,
  ⟨5089339,5294642⟩,
  ⟨5088517,5293848⟩,
  ⟨5087697,5293056⟩,
  ⟨5086878,5292266⟩,
  ⟨5086061,5291477⟩,
  ⟨5085246,5290689⟩,
  ⟨5084432,5289903⟩,
  ⟨5083620,5289119⟩,
  ⟨5082809,5288337⟩,
  ⟨5082000,5287556⟩,
  ⟨5081193,5286776⟩,
  ⟨5080387,5285998⟩,
  ⟨5079583,5285222⟩,
  ⟨5078781,5284447⟩,
  ⟨5077980,5283673⟩,
  ⟨5077180,5282902⟩,
  ⟨5076382,5282131⟩,
  ⟨5075586,5281362⟩,
  ⟨5074791,5280595⟩,
  ⟨5073998,5279829⟩
]

theorem screenB585100Block00448_00480 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00448 screenB585100Boundary00480 screenB585100Rows00448_00480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 448 screenB585100Rows00448_00480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows00480_00512 : List CellEndpoint := [
  ⟨5073207,5279065⟩,
  ⟨5072416,5278302⟩,
  ⟨5071628,5277541⟩,
  ⟨5070841,5276781⟩,
  ⟨5070055,5276023⟩,
  ⟨5069271,5275266⟩,
  ⟨5068489,5274510⟩,
  ⟨5067707,5273756⟩,
  ⟨5066928,5273004⟩,
  ⟨5066150,5272252⟩,
  ⟨5065373,5271503⟩,
  ⟨5064598,5270754⟩,
  ⟨5063824,5270008⟩,
  ⟨5063052,5269262⟩,
  ⟨5062281,5268518⟩,
  ⟨5061512,5267775⟩,
  ⟨5060744,5267034⟩,
  ⟨5059977,5266294⟩,
  ⟨5059212,5265556⟩,
  ⟨5058449,5264819⟩,
  ⟨5057687,5264083⟩,
  ⟨5056926,5263349⟩,
  ⟨5056166,5262616⟩,
  ⟨5055408,5261884⟩,
  ⟨5054652,5261154⟩,
  ⟨5053897,5260425⟩,
  ⟨5053143,5259698⟩,
  ⟨5052390,5258972⟩,
  ⟨5051639,5258247⟩,
  ⟨5050890,5257523⟩,
  ⟨5050141,5256801⟩,
  ⟨5049394,5256080⟩
]

theorem screenB585100Block00480_00512 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00480 screenB585100Boundary00512 screenB585100Rows00480_00512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 480 screenB585100Rows00480_00512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows00512_00544 : List CellEndpoint := [
  ⟨5048649,5255361⟩,
  ⟨5047905,5254643⟩,
  ⟨5047162,5253926⟩,
  ⟨5046420,5253210⟩,
  ⟨5045680,5252496⟩,
  ⟨5044941,5251783⟩,
  ⟨5044203,5251071⟩,
  ⟨5043467,5250361⟩,
  ⟨5042732,5249651⟩,
  ⟨5041998,5248944⟩,
  ⟨5041266,5248237⟩,
  ⟨5040535,5247532⟩,
  ⟨5039805,5246827⟩,
  ⟨5039077,5246125⟩,
  ⟨5038350,5245423⟩,
  ⟨5037624,5244723⟩,
  ⟨5036899,5244024⟩,
  ⟨5036176,5243326⟩,
  ⟨5035454,5242629⟩,
  ⟨5034733,5241934⟩,
  ⟨5034014,5241239⟩,
  ⟨5033295,5240546⟩,
  ⟨5032578,5239855⟩,
  ⟨5031862,5239164⟩,
  ⟨5031148,5238475⟩,
  ⟨5030434,5237786⟩,
  ⟨5029722,5237100⟩,
  ⟨5029012,5236414⟩,
  ⟨5028302,5235729⟩,
  ⟨5027593,5235046⟩,
  ⟨5026886,5234364⟩,
  ⟨5026180,5233682⟩
]

theorem screenB585100Block00512_00544 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00512 screenB585100Boundary00544 screenB585100Rows00512_00544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 512 screenB585100Rows00512_00544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows00544_00576 : List CellEndpoint := [
  ⟨5025475,5233003⟩,
  ⟨5024772,5232324⟩,
  ⟨5024069,5231646⟩,
  ⟨5023368,5230970⟩,
  ⟨5022668,5230295⟩,
  ⟨5021969,5229621⟩,
  ⟨5021272,5228948⟩,
  ⟨5020575,5228276⟩,
  ⟨5019880,5227605⟩,
  ⟨5019186,5226936⟩,
  ⟨5018493,5226267⟩,
  ⟨5017801,5225600⟩,
  ⟨5017110,5224934⟩,
  ⟨5016421,5224269⟩,
  ⟨5015732,5223605⟩,
  ⟨5015045,5222942⟩,
  ⟨5014359,5222280⟩,
  ⟨5013674,5221620⟩,
  ⟨5012990,5220960⟩,
  ⟨5012307,5220302⟩,
  ⟨5011626,5219644⟩,
  ⟨5010945,5218988⟩,
  ⟨5010266,5218333⟩,
  ⟨5009588,5217679⟩,
  ⟨5008911,5217026⟩,
  ⟨5008234,5216374⟩,
  ⟨5007560,5215723⟩,
  ⟨5006886,5215073⟩,
  ⟨5006213,5214425⟩,
  ⟨5005541,5213777⟩,
  ⟨5004871,5213130⟩,
  ⟨5004201,5212485⟩
]

theorem screenB585100Block00544_00576 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00544 screenB585100Boundary00576 screenB585100Rows00544_00576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 544 screenB585100Rows00544_00576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows00576_00608 : List CellEndpoint := [
  ⟨5003533,5211840⟩,
  ⟨5002866,5211197⟩,
  ⟨5002199,5210554⟩,
  ⟨5001534,5209913⟩,
  ⟨5000870,5209273⟩,
  ⟨5000207,5208633⟩,
  ⟨4999545,5207995⟩,
  ⟨4998884,5207358⟩,
  ⟨4998224,5206721⟩,
  ⟨4997565,5206086⟩,
  ⟨4996907,5205452⟩,
  ⟨4996250,5204819⟩,
  ⟨4995595,5204186⟩,
  ⟨4994940,5203555⟩,
  ⟨4994286,5202925⟩,
  ⟨4993634,5202296⟩,
  ⟨4992982,5201668⟩,
  ⟨4992331,5201040⟩,
  ⟨4991682,5200414⟩,
  ⟨4991033,5199789⟩,
  ⟨4990386,5199164⟩,
  ⟨4989739,5198541⟩,
  ⟨4989093,5197919⟩,
  ⟨4988449,5197297⟩,
  ⟨4987805,5196677⟩,
  ⟨4987163,5196058⟩,
  ⟨4986521,5195439⟩,
  ⟨4985880,5194821⟩,
  ⟨4985241,5194205⟩,
  ⟨4984602,5193589⟩,
  ⟨4983965,5192975⟩,
  ⟨4983328,5192361⟩
]

theorem screenB585100Block00576_00608 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00576 screenB585100Boundary00608 screenB585100Rows00576_00608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 576 screenB585100Rows00576_00608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows00608_00640 : List CellEndpoint := [
  ⟨4982692,5191748⟩,
  ⟨4982057,5191136⟩,
  ⟨4981424,5190525⟩,
  ⟨4980791,5189915⟩,
  ⟨4980159,5189306⟩,
  ⟨4979528,5188698⟩,
  ⟨4978898,5188091⟩,
  ⟨4978269,5187485⟩,
  ⟨4977641,5186879⟩,
  ⟨4977014,5186275⟩,
  ⟨4976387,5185671⟩,
  ⟨4975762,5185069⟩,
  ⟨4975138,5184467⟩,
  ⟨4974515,5183866⟩,
  ⟨4973892,5183266⟩,
  ⟨4973271,5182667⟩,
  ⟨4972650,5182069⟩,
  ⟨4972030,5181472⟩,
  ⟨4971411,5180876⟩,
  ⟨4970794,5180280⟩,
  ⟨4970177,5179686⟩,
  ⟨4969561,5179092⟩,
  ⟨4968946,5178499⟩,
  ⟨4968331,5177907⟩,
  ⟨4967718,5177316⟩,
  ⟨4967106,5176726⟩,
  ⟨4966494,5176137⟩,
  ⟨4965883,5175548⟩,
  ⟨4965274,5174961⟩,
  ⟨4964665,5174374⟩,
  ⟨4964057,5173788⟩,
  ⟨4963450,5173203⟩
]

theorem screenB585100Block00608_00640 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00608 screenB585100Boundary00640 screenB585100Rows00608_00640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 608 screenB585100Rows00608_00640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows00640_00672 : List CellEndpoint := [
  ⟨4962843,5172619⟩,
  ⟨4962238,5172036⟩,
  ⟨4961634,5171453⟩,
  ⟨4961030,5170872⟩,
  ⟨4960427,5170291⟩,
  ⟨4959825,5169711⟩,
  ⟨4959224,5169132⟩,
  ⟨4958624,5168554⟩,
  ⟨4958025,5167976⟩,
  ⟨4957427,5167400⟩,
  ⟨4956829,5166824⟩,
  ⟨4956232,5166249⟩,
  ⟨4955636,5165675⟩,
  ⟨4955041,5165102⟩,
  ⟨4954447,5164529⟩,
  ⟨4953854,5163958⟩,
  ⟨4953261,5163387⟩,
  ⟨4952670,5162817⟩,
  ⟨4952079,5162248⟩,
  ⟨4951489,5161679⟩,
  ⟨4950900,5161112⟩,
  ⟨4950311,5160545⟩,
  ⟨4949724,5159979⟩,
  ⟨4949137,5159414⟩,
  ⟨4948551,5158849⟩,
  ⟨4947966,5158286⟩,
  ⟨4947382,5157723⟩,
  ⟨4946798,5157161⟩,
  ⟨4946216,5156599⟩,
  ⟨4945634,5156039⟩,
  ⟨4945053,5155479⟩,
  ⟨4944472,5154920⟩
]

theorem screenB585100Block00640_00672 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00640 screenB585100Boundary00672 screenB585100Rows00640_00672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 640 screenB585100Rows00640_00672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows00672_00704 : List CellEndpoint := [
  ⟨4943893,5154362⟩,
  ⟨4943314,5153805⟩,
  ⟨4942737,5153248⟩,
  ⟨4942160,5152692⟩,
  ⟨4941583,5152137⟩,
  ⟨4941008,5151583⟩,
  ⟨4940433,5151029⟩,
  ⟨4939859,5150477⟩,
  ⟨4939286,5149925⟩,
  ⟨4938714,5149373⟩,
  ⟨4938142,5148823⟩,
  ⟨4937571,5148273⟩,
  ⟨4937001,5147724⟩,
  ⟨4936432,5147176⟩,
  ⟨4935864,5146628⟩,
  ⟨4935296,5146081⟩,
  ⟨4934729,5145535⟩,
  ⟨4934163,5144990⟩,
  ⟨4933597,5144446⟩,
  ⟨4933033,5143902⟩,
  ⟨4932469,5143359⟩,
  ⟨4931906,5142816⟩,
  ⟨4931343,5142275⟩,
  ⟨4930781,5141734⟩,
  ⟨4930221,5141194⟩,
  ⟨4929660,5140654⟩,
  ⟨4929101,5140115⟩,
  ⟨4928542,5139577⟩,
  ⟨4927984,5139040⟩,
  ⟨4927427,5138503⟩,
  ⟨4926871,5137968⟩,
  ⟨4926315,5137432⟩
]

theorem screenB585100Block00672_00704 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00672 screenB585100Boundary00704 screenB585100Rows00672_00704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 672 screenB585100Rows00672_00704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows00704_00736 : List CellEndpoint := [
  ⟨4925760,5136898⟩,
  ⟨4925206,5136364⟩,
  ⟨4924652,5135831⟩,
  ⟨4924099,5135299⟩,
  ⟨4923547,5134767⟩,
  ⟨4922996,5134236⟩,
  ⟨4922445,5133706⟩,
  ⟨4921895,5133176⟩,
  ⟨4921346,5132648⟩,
  ⟨4920797,5132119⟩,
  ⟨4920249,5131592⟩,
  ⟨4919702,5131065⟩,
  ⟨4919156,5130539⟩,
  ⟨4918610,5130014⟩,
  ⟨4918065,5129489⟩,
  ⟨4917521,5128965⟩,
  ⟨4916977,5128441⟩,
  ⟨4916435,5127919⟩,
  ⟨4915892,5127397⟩,
  ⟨4915351,5126875⟩,
  ⟨4914810,5126355⟩,
  ⟨4914270,5125835⟩,
  ⟨4913730,5125315⟩,
  ⟨4913192,5124797⟩,
  ⟨4912654,5124279⟩,
  ⟨4912116,5123761⟩,
  ⟨4911580,5123245⟩,
  ⟨4911044,5122729⟩,
  ⟨4910508,5122213⟩,
  ⟨4909974,5121698⟩,
  ⟨4909440,5121184⟩,
  ⟨4908906,5120671⟩
]

theorem screenB585100Block00704_00736 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00704 screenB585100Boundary00736 screenB585100Rows00704_00736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 704 screenB585100Rows00704_00736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows00736_00768 : List CellEndpoint := [
  ⟨4908374,5120158⟩,
  ⟨4907842,5119646⟩,
  ⟨4907310,5119135⟩,
  ⟨4906780,5118624⟩,
  ⟨4906250,5118114⟩,
  ⟨4905720,5117604⟩,
  ⟨4905192,5117095⟩,
  ⟨4904664,5116587⟩,
  ⟨4904136,5116079⟩,
  ⟨4903610,5115572⟩,
  ⟨4903084,5115066⟩,
  ⟨4902558,5114560⟩,
  ⟨4902033,5114055⟩,
  ⟨4901509,5113551⟩,
  ⟨4900986,5113047⟩,
  ⟨4900463,5112543⟩,
  ⟨4899941,5112041⟩,
  ⟨4899419,5111539⟩,
  ⟨4898899,5111038⟩,
  ⟨4898378,5110537⟩,
  ⟨4897859,5110037⟩,
  ⟨4897340,5109537⟩,
  ⟨4896821,5109038⟩,
  ⟨4896304,5108540⟩,
  ⟨4895787,5108042⟩,
  ⟨4895270,5107545⟩,
  ⟨4894754,5107049⟩,
  ⟨4894239,5106553⟩,
  ⟨4893725,5106058⟩,
  ⟨4893211,5105563⟩,
  ⟨4892697,5105069⟩,
  ⟨4892185,5104576⟩
]

theorem screenB585100Block00736_00768 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00736 screenB585100Boundary00768 screenB585100Rows00736_00768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 736 screenB585100Rows00736_00768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows00768_00800 : List CellEndpoint := [
  ⟨4891672,5104083⟩,
  ⟨4891161,5103591⟩,
  ⟨4890650,5103099⟩,
  ⟨4890140,5102608⟩,
  ⟨4889630,5102117⟩,
  ⟨4889121,5101628⟩,
  ⟨4888613,5101138⟩,
  ⟨4888105,5100650⟩,
  ⟨4887598,5100161⟩,
  ⟨4887091,5099674⟩,
  ⟨4886585,5099187⟩,
  ⟨4886080,5098701⟩,
  ⟨4885575,5098215⟩,
  ⟨4885071,5097730⟩,
  ⟨4884567,5097245⟩,
  ⟨4884064,5096761⟩,
  ⟨4883562,5096278⟩,
  ⟨4883060,5095795⟩,
  ⟨4882559,5095312⟩,
  ⟨4882058,5094831⟩,
  ⟨4881558,5094349⟩,
  ⟨4881058,5093869⟩,
  ⟨4880560,5093389⟩,
  ⟨4880061,5092909⟩,
  ⟨4879563,5092430⟩,
  ⟨4879066,5091952⟩,
  ⟨4878570,5091474⟩,
  ⟨4878074,5090997⟩,
  ⟨4877578,5090520⟩,
  ⟨4877083,5090044⟩,
  ⟨4876589,5089569⟩,
  ⟨4876096,5089094⟩
]

theorem screenB585100Block00768_00800 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00768 screenB585100Boundary00800 screenB585100Rows00768_00800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 768 screenB585100Rows00768_00800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows00800_00832 : List CellEndpoint := [
  ⟨4875602,5088619⟩,
  ⟨4875110,5088145⟩,
  ⟨4874618,5087672⟩,
  ⟨4874126,5087199⟩,
  ⟨4873636,5086727⟩,
  ⟨4873145,5086255⟩,
  ⟨4872656,5085784⟩,
  ⟨4872166,5085313⟩,
  ⟨4871678,5084843⟩,
  ⟨4871190,5084374⟩,
  ⟨4870702,5083905⟩,
  ⟨4870215,5083436⟩,
  ⟨4869729,5082968⟩,
  ⟨4869243,5082501⟩,
  ⟨4868758,5082034⟩,
  ⟨4868273,5081568⟩,
  ⟨4867789,5081102⟩,
  ⟨4867305,5080637⟩,
  ⟨4866822,5080172⟩,
  ⟨4866340,5079708⟩,
  ⟨4865857,5079244⟩,
  ⟨4865376,5078781⟩,
  ⟨4864895,5078318⟩,
  ⟨4864415,5077856⟩,
  ⟨4863935,5077395⟩,
  ⟨4863456,5076934⟩,
  ⟨4862977,5076473⟩,
  ⟨4862499,5076013⟩,
  ⟨4862021,5075554⟩,
  ⟨4861544,5075095⟩,
  ⟨4861067,5074636⟩,
  ⟨4860591,5074178⟩
]

theorem screenB585100Block00800_00832 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00800 screenB585100Boundary00832 screenB585100Rows00800_00832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 800 screenB585100Rows00800_00832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows00832_00864 : List CellEndpoint := [
  ⟨4860115,5073721⟩,
  ⟨4859640,5073264⟩,
  ⟨4859166,5072807⟩,
  ⟨4858692,5072351⟩,
  ⟨4858218,5071896⟩,
  ⟨4857745,5071441⟩,
  ⟨4857273,5070987⟩,
  ⟨4856801,5070533⟩,
  ⟨4856330,5070079⟩,
  ⟨4855859,5069627⟩,
  ⟨4855388,5069174⟩,
  ⟨4854919,5068722⟩,
  ⟨4854449,5068271⟩,
  ⟨4853980,5067820⟩,
  ⟨4853512,5067370⟩,
  ⟨4853044,5066920⟩,
  ⟨4852577,5066470⟩,
  ⟨4852110,5066021⟩,
  ⟨4851644,5065573⟩,
  ⟨4851178,5065125⟩,
  ⟨4850713,5064678⟩,
  ⟨4850248,5064231⟩,
  ⟨4849784,5063784⟩,
  ⟨4849320,5063338⟩,
  ⟨4848857,5062893⟩,
  ⟨4848394,5062448⟩,
  ⟨4847932,5062003⟩,
  ⟨4847470,5061559⟩,
  ⟨4847009,5061115⟩,
  ⟨4846548,5060672⟩,
  ⟨4846088,5060230⟩,
  ⟨4845628,5059788⟩
]

theorem screenB585100Block00832_00864 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00832 screenB585100Boundary00864 screenB585100Rows00832_00864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 832 screenB585100Rows00832_00864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows00864_00896 : List CellEndpoint := [
  ⟨4845169,5059346⟩,
  ⟨4844710,5058905⟩,
  ⟨4844252,5058464⟩,
  ⟨4843794,5058024⟩,
  ⟨4843337,5057584⟩,
  ⟨4842880,5057145⟩,
  ⟨4842423,5056706⟩,
  ⟨4841967,5056267⟩,
  ⟨4841512,5055830⟩,
  ⟨4841057,5055392⟩,
  ⟨4840603,5054955⟩,
  ⟨4840149,5054519⟩,
  ⟨4839695,5054083⟩,
  ⟨4839242,5053647⟩,
  ⟨4838790,5053212⟩,
  ⟨4838338,5052777⟩,
  ⟨4837886,5052343⟩,
  ⟨4837435,5051909⟩,
  ⟨4836984,5051476⟩,
  ⟨4836534,5051043⟩,
  ⟨4836085,5050611⟩,
  ⟨4835635,5050179⟩,
  ⟨4835187,5049748⟩,
  ⟨4834738,5049317⟩,
  ⟨4834291,5048886⟩,
  ⟨4833843,5048456⟩,
  ⟨4833396,5048026⟩,
  ⟨4832950,5047597⟩,
  ⟨4832504,5047168⟩,
  ⟨4832058,5046740⟩,
  ⟨4831613,5046312⟩,
  ⟨4831169,5045885⟩
]

theorem screenB585100Block00864_00896 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00864 screenB585100Boundary00896 screenB585100Rows00864_00896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 864 screenB585100Rows00864_00896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows00896_00928 : List CellEndpoint := [
  ⟨4830725,5045458⟩,
  ⟨4830281,5045031⟩,
  ⟨4829838,5044605⟩,
  ⟨4829395,5044179⟩,
  ⟨4828953,5043754⟩,
  ⟨4828511,5043329⟩,
  ⟨4828069,5042905⟩,
  ⟨4827629,5042481⟩,
  ⟨4827188,5042058⟩,
  ⟨4826748,5041635⟩,
  ⟨4826308,5041212⟩,
  ⟨4825869,5040790⟩,
  ⟨4825431,5040368⟩,
  ⟨4824992,5039947⟩,
  ⟨4824554,5039526⟩,
  ⟨4824117,5039106⟩,
  ⟨4823680,5038686⟩,
  ⟨4823244,5038266⟩,
  ⟨4822808,5037847⟩,
  ⟨4822372,5037428⟩,
  ⟨4821937,5037010⟩,
  ⟨4821502,5036592⟩,
  ⟨4821068,5036174⟩,
  ⟨4820634,5035757⟩,
  ⟨4820201,5035341⟩,
  ⟨4819768,5034925⟩,
  ⟨4819335,5034509⟩,
  ⟨4818903,5034094⟩,
  ⟨4818471,5033679⟩,
  ⟨4818040,5033264⟩,
  ⟨4817609,5032850⟩,
  ⟨4817179,5032436⟩
]

theorem screenB585100Block00896_00928 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00896 screenB585100Boundary00928 screenB585100Rows00896_00928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 896 screenB585100Rows00896_00928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows00928_00960 : List CellEndpoint := [
  ⟨4816749,5032023⟩,
  ⟨4816319,5031610⟩,
  ⟨4815890,5031198⟩,
  ⟨4815461,5030786⟩,
  ⟨4815033,5030374⟩,
  ⟨4814605,5029963⟩,
  ⟨4814178,5029552⟩,
  ⟨4813751,5029142⟩,
  ⟨4813324,5028732⟩,
  ⟨4812898,5028322⟩,
  ⟨4812472,5027913⟩,
  ⟨4812047,5027504⟩,
  ⟨4811622,5027096⟩,
  ⟨4811198,5026688⟩,
  ⟨4810774,5026280⟩,
  ⟨4810350,5025873⟩,
  ⟨4809927,5025466⟩,
  ⟨4809504,5025060⟩,
  ⟨4809081,5024654⟩,
  ⟨4808659,5024248⟩,
  ⟨4808238,5023843⟩,
  ⟨4807817,5023438⟩,
  ⟨4807396,5023034⟩,
  ⟨4806975,5022630⟩,
  ⟨4806555,5022226⟩,
  ⟨4806136,5021823⟩,
  ⟨4805717,5021421⟩,
  ⟨4805298,5021018⟩,
  ⟨4804880,5020616⟩,
  ⟨4804462,5020214⟩,
  ⟨4804044,5019813⟩,
  ⟨4803627,5019412⟩
]

theorem screenB585100Block00928_00960 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00928 screenB585100Boundary00960 screenB585100Rows00928_00960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 928 screenB585100Rows00928_00960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows00960_00992 : List CellEndpoint := [
  ⟨4803210,5019012⟩,
  ⟨4802794,5018612⟩,
  ⟨4802378,5018212⟩,
  ⟨4801963,5017813⟩,
  ⟨4801547,5017414⟩,
  ⟨4801133,5017015⟩,
  ⟨4800718,5016617⟩,
  ⟨4800304,5016220⟩,
  ⟨4799891,5015822⟩,
  ⟨4799478,5015425⟩,
  ⟨4799065,5015029⟩,
  ⟨4798652,5014632⟩,
  ⟨4798240,5014236⟩,
  ⟨4797829,5013841⟩,
  ⟨4797418,5013446⟩,
  ⟨4797007,5013051⟩,
  ⟨4796596,5012657⟩,
  ⟨4796186,5012263⟩,
  ⟨4795777,5011869⟩,
  ⟨4795367,5011476⟩,
  ⟨4794959,5011083⟩,
  ⟨4794550,5010691⟩,
  ⟨4794142,5010298⟩,
  ⟨4793734,5009907⟩,
  ⟨4793327,5009515⟩,
  ⟨4792920,5009124⟩,
  ⟨4792513,5008734⟩,
  ⟨4792107,5008343⟩,
  ⟨4791701,5007953⟩,
  ⟨4791296,5007564⟩,
  ⟨4790891,5007175⟩,
  ⟨4790486,5006786⟩
]

theorem screenB585100Block00960_00992 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00960 screenB585100Boundary00992 screenB585100Rows00960_00992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 960 screenB585100Rows00960_00992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows00992_01024 : List CellEndpoint := [
  ⟨4790082,5006398⟩,
  ⟨4789678,5006009⟩,
  ⟨4789274,5005622⟩,
  ⟨4788871,5005234⟩,
  ⟨4788468,5004847⟩,
  ⟨4788066,5004461⟩,
  ⟨4787664,5004074⟩,
  ⟨4787262,5003689⟩,
  ⟨4786860,5003303⟩,
  ⟨4786460,5002918⟩,
  ⟨4786059,5002533⟩,
  ⟨4785659,5002148⟩,
  ⟨4785259,5001764⟩,
  ⟨4784859,5001381⟩,
  ⟨4784460,5000997⟩,
  ⟨4784061,5000614⟩,
  ⟨4783663,5000231⟩,
  ⟨4783265,4999849⟩,
  ⟨4782867,4999467⟩,
  ⟨4782470,4999085⟩,
  ⟨4782073,4998704⟩,
  ⟨4781676,4998323⟩,
  ⟨4781280,4997942⟩,
  ⟨4780884,4997562⟩,
  ⟨4780489,4997182⟩,
  ⟨4780094,4996803⟩,
  ⟨4779699,4996423⟩,
  ⟨4779304,4996045⟩,
  ⟨4778910,4995666⟩,
  ⟨4778517,4995288⟩,
  ⟨4778123,4994910⟩,
  ⟨4777730,4994533⟩
]

theorem screenB585100Block00992_01024 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00992 screenB585100Boundary01024 screenB585100Rows00992_01024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 992 screenB585100Rows00992_01024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows00000_00064 : List CellEndpoint := screenB585100Rows00000_00032++screenB585100Rows00032_00064
theorem screenB585100Block00000_00064 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00000 screenB585100Boundary00064 screenB585100Rows00000_00064 :=
  screenB585100Block00000_00032.append screenB585100Block00032_00064

def screenB585100Rows00064_00128 : List CellEndpoint := screenB585100Rows00064_00096++screenB585100Rows00096_00128
theorem screenB585100Block00064_00128 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00064 screenB585100Boundary00128 screenB585100Rows00064_00128 :=
  screenB585100Block00064_00096.append screenB585100Block00096_00128

def screenB585100Rows00000_00128 : List CellEndpoint := screenB585100Rows00000_00064++screenB585100Rows00064_00128
theorem screenB585100Block00000_00128 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00000 screenB585100Boundary00128 screenB585100Rows00000_00128 :=
  screenB585100Block00000_00064.append screenB585100Block00064_00128

def screenB585100Rows00128_00192 : List CellEndpoint := screenB585100Rows00128_00160++screenB585100Rows00160_00192
theorem screenB585100Block00128_00192 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00128 screenB585100Boundary00192 screenB585100Rows00128_00192 :=
  screenB585100Block00128_00160.append screenB585100Block00160_00192

def screenB585100Rows00192_00256 : List CellEndpoint := screenB585100Rows00192_00224++screenB585100Rows00224_00256
theorem screenB585100Block00192_00256 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00192 screenB585100Boundary00256 screenB585100Rows00192_00256 :=
  screenB585100Block00192_00224.append screenB585100Block00224_00256

def screenB585100Rows00128_00256 : List CellEndpoint := screenB585100Rows00128_00192++screenB585100Rows00192_00256
theorem screenB585100Block00128_00256 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00128 screenB585100Boundary00256 screenB585100Rows00128_00256 :=
  screenB585100Block00128_00192.append screenB585100Block00192_00256

def screenB585100Rows00000_00256 : List CellEndpoint := screenB585100Rows00000_00128++screenB585100Rows00128_00256
theorem screenB585100Block00000_00256 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00000 screenB585100Boundary00256 screenB585100Rows00000_00256 :=
  screenB585100Block00000_00128.append screenB585100Block00128_00256

def screenB585100Rows00256_00320 : List CellEndpoint := screenB585100Rows00256_00288++screenB585100Rows00288_00320
theorem screenB585100Block00256_00320 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00256 screenB585100Boundary00320 screenB585100Rows00256_00320 :=
  screenB585100Block00256_00288.append screenB585100Block00288_00320

def screenB585100Rows00320_00384 : List CellEndpoint := screenB585100Rows00320_00352++screenB585100Rows00352_00384
theorem screenB585100Block00320_00384 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00320 screenB585100Boundary00384 screenB585100Rows00320_00384 :=
  screenB585100Block00320_00352.append screenB585100Block00352_00384

def screenB585100Rows00256_00384 : List CellEndpoint := screenB585100Rows00256_00320++screenB585100Rows00320_00384
theorem screenB585100Block00256_00384 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00256 screenB585100Boundary00384 screenB585100Rows00256_00384 :=
  screenB585100Block00256_00320.append screenB585100Block00320_00384

def screenB585100Rows00384_00448 : List CellEndpoint := screenB585100Rows00384_00416++screenB585100Rows00416_00448
theorem screenB585100Block00384_00448 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00384 screenB585100Boundary00448 screenB585100Rows00384_00448 :=
  screenB585100Block00384_00416.append screenB585100Block00416_00448

def screenB585100Rows00448_00512 : List CellEndpoint := screenB585100Rows00448_00480++screenB585100Rows00480_00512
theorem screenB585100Block00448_00512 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00448 screenB585100Boundary00512 screenB585100Rows00448_00512 :=
  screenB585100Block00448_00480.append screenB585100Block00480_00512

def screenB585100Rows00384_00512 : List CellEndpoint := screenB585100Rows00384_00448++screenB585100Rows00448_00512
theorem screenB585100Block00384_00512 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00384 screenB585100Boundary00512 screenB585100Rows00384_00512 :=
  screenB585100Block00384_00448.append screenB585100Block00448_00512

def screenB585100Rows00256_00512 : List CellEndpoint := screenB585100Rows00256_00384++screenB585100Rows00384_00512
theorem screenB585100Block00256_00512 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00256 screenB585100Boundary00512 screenB585100Rows00256_00512 :=
  screenB585100Block00256_00384.append screenB585100Block00384_00512

def screenB585100Rows00000_00512 : List CellEndpoint := screenB585100Rows00000_00256++screenB585100Rows00256_00512
theorem screenB585100Block00000_00512 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00000 screenB585100Boundary00512 screenB585100Rows00000_00512 :=
  screenB585100Block00000_00256.append screenB585100Block00256_00512

def screenB585100Rows00512_00576 : List CellEndpoint := screenB585100Rows00512_00544++screenB585100Rows00544_00576
theorem screenB585100Block00512_00576 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00512 screenB585100Boundary00576 screenB585100Rows00512_00576 :=
  screenB585100Block00512_00544.append screenB585100Block00544_00576

def screenB585100Rows00576_00640 : List CellEndpoint := screenB585100Rows00576_00608++screenB585100Rows00608_00640
theorem screenB585100Block00576_00640 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00576 screenB585100Boundary00640 screenB585100Rows00576_00640 :=
  screenB585100Block00576_00608.append screenB585100Block00608_00640

def screenB585100Rows00512_00640 : List CellEndpoint := screenB585100Rows00512_00576++screenB585100Rows00576_00640
theorem screenB585100Block00512_00640 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00512 screenB585100Boundary00640 screenB585100Rows00512_00640 :=
  screenB585100Block00512_00576.append screenB585100Block00576_00640

def screenB585100Rows00640_00704 : List CellEndpoint := screenB585100Rows00640_00672++screenB585100Rows00672_00704
theorem screenB585100Block00640_00704 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00640 screenB585100Boundary00704 screenB585100Rows00640_00704 :=
  screenB585100Block00640_00672.append screenB585100Block00672_00704

def screenB585100Rows00704_00768 : List CellEndpoint := screenB585100Rows00704_00736++screenB585100Rows00736_00768
theorem screenB585100Block00704_00768 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00704 screenB585100Boundary00768 screenB585100Rows00704_00768 :=
  screenB585100Block00704_00736.append screenB585100Block00736_00768

def screenB585100Rows00640_00768 : List CellEndpoint := screenB585100Rows00640_00704++screenB585100Rows00704_00768
theorem screenB585100Block00640_00768 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00640 screenB585100Boundary00768 screenB585100Rows00640_00768 :=
  screenB585100Block00640_00704.append screenB585100Block00704_00768

def screenB585100Rows00512_00768 : List CellEndpoint := screenB585100Rows00512_00640++screenB585100Rows00640_00768
theorem screenB585100Block00512_00768 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00512 screenB585100Boundary00768 screenB585100Rows00512_00768 :=
  screenB585100Block00512_00640.append screenB585100Block00640_00768

def screenB585100Rows00768_00832 : List CellEndpoint := screenB585100Rows00768_00800++screenB585100Rows00800_00832
theorem screenB585100Block00768_00832 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00768 screenB585100Boundary00832 screenB585100Rows00768_00832 :=
  screenB585100Block00768_00800.append screenB585100Block00800_00832

def screenB585100Rows00832_00896 : List CellEndpoint := screenB585100Rows00832_00864++screenB585100Rows00864_00896
theorem screenB585100Block00832_00896 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00832 screenB585100Boundary00896 screenB585100Rows00832_00896 :=
  screenB585100Block00832_00864.append screenB585100Block00864_00896

def screenB585100Rows00768_00896 : List CellEndpoint := screenB585100Rows00768_00832++screenB585100Rows00832_00896
theorem screenB585100Block00768_00896 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00768 screenB585100Boundary00896 screenB585100Rows00768_00896 :=
  screenB585100Block00768_00832.append screenB585100Block00832_00896

def screenB585100Rows00896_00960 : List CellEndpoint := screenB585100Rows00896_00928++screenB585100Rows00928_00960
theorem screenB585100Block00896_00960 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00896 screenB585100Boundary00960 screenB585100Rows00896_00960 :=
  screenB585100Block00896_00928.append screenB585100Block00928_00960

def screenB585100Rows00960_01024 : List CellEndpoint := screenB585100Rows00960_00992++screenB585100Rows00992_01024
theorem screenB585100Block00960_01024 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00960 screenB585100Boundary01024 screenB585100Rows00960_01024 :=
  screenB585100Block00960_00992.append screenB585100Block00992_01024

def screenB585100Rows00896_01024 : List CellEndpoint := screenB585100Rows00896_00960++screenB585100Rows00960_01024
theorem screenB585100Block00896_01024 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00896 screenB585100Boundary01024 screenB585100Rows00896_01024 :=
  screenB585100Block00896_00960.append screenB585100Block00960_01024

def screenB585100Rows00768_01024 : List CellEndpoint := screenB585100Rows00768_00896++screenB585100Rows00896_01024
theorem screenB585100Block00768_01024 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00768 screenB585100Boundary01024 screenB585100Rows00768_01024 :=
  screenB585100Block00768_00896.append screenB585100Block00896_01024

def screenB585100Rows00512_01024 : List CellEndpoint := screenB585100Rows00512_00768++screenB585100Rows00768_01024
theorem screenB585100Block00512_01024 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00512 screenB585100Boundary01024 screenB585100Rows00512_01024 :=
  screenB585100Block00512_00768.append screenB585100Block00768_01024

def screenB585100Rows00000_01024 : List CellEndpoint := screenB585100Rows00000_00512++screenB585100Rows00512_01024
theorem screenB585100Block00000_01024 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00000 screenB585100Boundary01024 screenB585100Rows00000_01024 :=
  screenB585100Block00000_00512.append screenB585100Block00512_01024

end V8.RealModel.ScreenGrid
