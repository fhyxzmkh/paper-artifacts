import V8Math.ScreenA387000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA387000Rows00000_00032 : List CellEndpoint := [
  ⟨6997137,8000000⟩,
  ⟨6800167,7149524⟩,
  ⟨6682363,6956708⟩,
  ⟨6597556,6841494⟩,
  ⟨6531048,6758605⟩,
  ⟨6476221,6693632⟩,
  ⟨6429517,6640093⟩,
  ⟨6388796,6594501⟩,
  ⟨6352671,6554762⟩,
  ⟨6320188,6519517⟩,
  ⟨6290666,6487834⟩,
  ⟨6263599,6459045⟩,
  ⟨6238600,6432655⟩,
  ⟨6215370,6408287⟩,
  ⟨6193668,6385646⟩,
  ⟨6173301,6364499⟩,
  ⟨6154111,6344656⟩,
  ⟨6135966,6325962⟩,
  ⟨6118755,6308289⟩,
  ⟨6102384,6291528⟩,
  ⟨6086773,6275587⟩,
  ⟨6071853,6260388⟩,
  ⟨6057564,6245864⟩,
  ⟨6043853,6231955⟩,
  ⟨6030673,6218610⟩,
  ⟨6017985,6205785⟩,
  ⟨6005752,6193439⟩,
  ⟨5993941,6181536⟩,
  ⟨5982524,6170046⟩,
  ⟨5971474,6158939⟩,
  ⟨5960767,6148191⟩,
  ⟨5950384,6137779⟩
]

theorem screenA387000Block00000_00032 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00000 screenA387000Boundary00032 screenA387000Rows00000_00032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 0 screenA387000Rows00000_00032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows00032_00064 : List CellEndpoint := [
  ⟨5940303,6127681⟩,
  ⟨5930508,6117878⟩,
  ⟨5920982,6108354⟩,
  ⟨5911711,6099093⟩,
  ⟨5902680,6090079⟩,
  ⟨5893877,6081300⟩,
  ⟨5885292,6072744⟩,
  ⟨5876912,6064399⟩,
  ⟨5868728,6056255⟩,
  ⟨5860731,6048302⟩,
  ⟨5852912,6040531⟩,
  ⟨5845263,6032933⟩,
  ⟨5837777,6025502⟩,
  ⟨5830446,6018229⟩,
  ⟨5823265,6011108⟩,
  ⟨5816227,6004132⟩,
  ⟨5809326,5997295⟩,
  ⟨5802557,5990593⟩,
  ⟨5795915,5984019⟩,
  ⟨5789395,5977568⟩,
  ⟨5782992,5971236⟩,
  ⟨5776702,5965019⟩,
  ⟨5770522,5958912⟩,
  ⟨5764447,5952911⟩,
  ⟨5758473,5947012⟩,
  ⟨5752597,5941213⟩,
  ⟨5746817,5935509⟩,
  ⟨5741128,5929898⟩,
  ⟨5735528,5924376⟩,
  ⟨5730014,5918940⟩,
  ⟨5724583,5913589⟩,
  ⟨5719233,5908318⟩
]

theorem screenA387000Block00032_00064 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00032 screenA387000Boundary00064 screenA387000Rows00032_00064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 32 screenA387000Rows00032_00064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows00064_00096 : List CellEndpoint := [
  ⟨5713962,5903126⟩,
  ⟨5708766,5898011⟩,
  ⟨5703644,5892969⟩,
  ⟨5698594,5887999⟩,
  ⟨5693614,5883099⟩,
  ⟨5688701,5878267⟩,
  ⟨5683853,5873500⟩,
  ⟨5679070,5868797⟩,
  ⟨5674349,5864157⟩,
  ⟨5669688,5859578⟩,
  ⟨5665087,5855057⟩,
  ⟨5660543,5850594⟩,
  ⟨5656055,5846186⟩,
  ⟨5651622,5841834⟩,
  ⟨5647242,5837534⟩,
  ⟨5642913,5833286⟩,
  ⟨5638636,5829089⟩,
  ⟨5634408,5824941⟩,
  ⟨5630228,5820841⟩,
  ⟨5626096,5816788⟩,
  ⟨5622009,5812782⟩,
  ⟨5617968,5808820⟩,
  ⟨5613971,5804901⟩,
  ⟨5610016,5801026⟩,
  ⟨5606104,5797192⟩,
  ⟨5602233,5793400⟩,
  ⟨5598402,5789647⟩,
  ⟨5594611,5785934⟩,
  ⟨5590858,5782259⟩,
  ⟨5587143,5778622⟩,
  ⟨5583465,5775021⟩,
  ⟨5579824,5771457⟩
]

theorem screenA387000Block00064_00096 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00064 screenA387000Boundary00096 screenA387000Rows00064_00096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 64 screenA387000Rows00064_00096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows00096_00128 : List CellEndpoint := [
  ⟨5576217,5767927⟩,
  ⟨5572646,5764433⟩,
  ⟨5569109,5760972⟩,
  ⟨5565605,5757544⟩,
  ⟨5562134,5754149⟩,
  ⟨5558695,5750786⟩,
  ⟨5555288,5747454⟩,
  ⟨5551912,5744152⟩,
  ⟨5548566,5740881⟩,
  ⟨5545250,5737640⟩,
  ⟨5541964,5734427⟩,
  ⟨5538706,5731243⟩,
  ⟨5535476,5728087⟩,
  ⟨5532274,5724958⟩,
  ⟨5529099,5721857⟩,
  ⟨5525951,5718782⟩,
  ⟨5522830,5715733⟩,
  ⟨5519734,5712709⟩,
  ⟨5516664,5709711⟩,
  ⟨5513618,5706737⟩,
  ⟨5510598,5703788⟩,
  ⟨5507601,5700862⟩,
  ⟨5504628,5697960⟩,
  ⟨5501679,5695081⟩,
  ⟨5498752,5692225⟩,
  ⟨5495849,5689391⟩,
  ⟨5492967,5686580⟩,
  ⟨5490108,5683789⟩,
  ⟨5487269,5681021⟩,
  ⟨5484453,5678273⟩,
  ⟨5481657,5675546⟩,
  ⟨5478882,5672839⟩
]

theorem screenA387000Block00096_00128 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00096 screenA387000Boundary00128 screenA387000Rows00096_00128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 96 screenA387000Rows00096_00128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows00128_00160 : List CellEndpoint := [
  ⟨5476127,5670152⟩,
  ⟨5473392,5667485⟩,
  ⟨5470676,5664837⟩,
  ⟨5467980,5662209⟩,
  ⟨5465304,5659599⟩,
  ⟨5462646,5657008⟩,
  ⟨5460006,5654435⟩,
  ⟨5457385,5651880⟩,
  ⟨5454782,5649343⟩,
  ⟨5452197,5646824⟩,
  ⟨5449629,5644321⟩,
  ⟨5447079,5641836⟩,
  ⟨5444545,5639368⟩,
  ⟨5442028,5636916⟩,
  ⟨5439528,5634480⟩,
  ⟨5437045,5632061⟩,
  ⟨5434577,5629657⟩,
  ⟨5432125,5627270⟩,
  ⟨5429689,5624897⟩,
  ⟨5427269,5622540⟩,
  ⟨5424864,5620198⟩,
  ⟨5422473,5617871⟩,
  ⟨5420098,5615558⟩,
  ⟨5417738,5613260⟩,
  ⟨5415392,5610976⟩,
  ⟨5413060,5608707⟩,
  ⟨5410743,5606451⟩,
  ⟨5408439,5604209⟩,
  ⟨5406149,5601980⟩,
  ⟨5403873,5599765⟩,
  ⟨5401611,5597564⟩,
  ⟨5399361,5595375⟩
]

theorem screenA387000Block00128_00160 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00128 screenA387000Boundary00160 screenA387000Rows00128_00160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 128 screenA387000Rows00128_00160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows00160_00192 : List CellEndpoint := [
  ⟨5397125,5593199⟩,
  ⟨5394902,5591036⟩,
  ⟨5392692,5588886⟩,
  ⟨5390494,5586748⟩,
  ⟨5388309,5584622⟩,
  ⟨5386136,5582509⟩,
  ⟨5383976,5580407⟩,
  ⟨5381827,5578318⟩,
  ⟨5379691,5576240⟩,
  ⟨5377566,5574174⟩,
  ⟨5375453,5572119⟩,
  ⟨5373351,5570075⟩,
  ⟨5371261,5568043⟩,
  ⟨5369183,5566022⟩,
  ⟨5367115,5564012⟩,
  ⟨5365058,5562013⟩,
  ⟨5363013,5560024⟩,
  ⟨5360978,5558046⟩,
  ⟨5358954,5556079⟩,
  ⟨5356940,5554122⟩,
  ⟨5354937,5552175⟩,
  ⟨5352944,5550238⟩,
  ⟨5350962,5548311⟩,
  ⟨5348989,5546395⟩,
  ⟨5347027,5544488⟩,
  ⟨5345074,5542590⟩,
  ⟨5343131,5540703⟩,
  ⟨5341198,5538825⟩,
  ⟨5339275,5536956⟩,
  ⟨5337361,5535097⟩,
  ⟨5335456,5533247⟩,
  ⟨5333561,5531406⟩
]

theorem screenA387000Block00160_00192 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00160 screenA387000Boundary00192 screenA387000Rows00160_00192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 160 screenA387000Rows00160_00192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows00192_00224 : List CellEndpoint := [
  ⟨5331675,5529574⟩,
  ⟨5329798,5527751⟩,
  ⟨5327931,5525937⟩,
  ⟨5326072,5524131⟩,
  ⟨5324222,5522335⟩,
  ⟨5322380,5520547⟩,
  ⟨5320548,5518767⟩,
  ⟨5318724,5516996⟩,
  ⟨5316908,5515233⟩,
  ⟨5315101,5513479⟩,
  ⟨5313303,5511732⟩,
  ⟨5311512,5509994⟩,
  ⟨5309730,5508264⟩,
  ⟨5307956,5506542⟩,
  ⟨5306190,5504827⟩,
  ⟨5304432,5503121⟩,
  ⟨5302681,5501422⟩,
  ⟨5300939,5499731⟩,
  ⟨5299204,5498047⟩,
  ⟨5297477,5496371⟩,
  ⟨5295758,5494702⟩,
  ⟨5294046,5493041⟩,
  ⟨5292342,5491387⟩,
  ⟨5290645,5489740⟩,
  ⟨5288955,5488101⟩,
  ⟨5287272,5486469⟩,
  ⟨5285597,5484843⟩,
  ⟨5283929,5483225⟩,
  ⟨5282268,5481613⟩,
  ⟨5280614,5480009⟩,
  ⟨5278967,5478411⟩,
  ⟨5277327,5476820⟩
]

theorem screenA387000Block00192_00224 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00192 screenA387000Boundary00224 screenA387000Rows00192_00224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 192 screenA387000Rows00192_00224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows00224_00256 : List CellEndpoint := [
  ⟨5275694,5475236⟩,
  ⟨5274067,5473658⟩,
  ⟨5272447,5472087⟩,
  ⟨5270834,5470522⟩,
  ⟨5269228,5468964⟩,
  ⟨5267628,5467412⟩,
  ⟨5266034,5465867⟩,
  ⟨5264447,5464328⟩,
  ⟨5262866,5462795⟩,
  ⟨5261292,5461268⟩,
  ⟨5259724,5459747⟩,
  ⟨5258162,5458233⟩,
  ⟨5256606,5456725⟩,
  ⟨5255056,5455222⟩,
  ⟨5253513,5453726⟩,
  ⟨5251975,5452235⟩,
  ⟨5250444,5450750⟩,
  ⟨5248918,5449271⟩,
  ⟨5247398,5447798⟩,
  ⟨5245885,5446331⟩,
  ⟨5244376,5444869⟩,
  ⟨5242874,5443412⟩,
  ⟨5241377,5441962⟩,
  ⟨5239886,5440517⟩,
  ⟨5238401,5439077⟩,
  ⟨5236921,5437643⟩,
  ⟨5235447,5436214⟩,
  ⟨5233978,5434790⟩,
  ⟨5232514,5433372⟩,
  ⟨5231056,5431959⟩,
  ⟨5229604,5430551⟩,
  ⟨5228156,5429149⟩
]

theorem screenA387000Block00224_00256 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00224 screenA387000Boundary00256 screenA387000Rows00224_00256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 224 screenA387000Rows00224_00256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows00256_00288 : List CellEndpoint := [
  ⟨5226714,5427752⟩,
  ⟨5225277,5426359⟩,
  ⟨5223845,5424972⟩,
  ⟨5222419,5423590⟩,
  ⟨5220997,5422213⟩,
  ⟨5219581,5420841⟩,
  ⟨5218170,5419473⟩,
  ⟨5216763,5418111⟩,
  ⟨5215362,5416754⟩,
  ⟨5213966,5415401⟩,
  ⟨5212574,5414053⟩,
  ⟨5211187,5412710⟩,
  ⟨5209805,5411371⟩,
  ⟨5208428,5410037⟩,
  ⟨5207056,5408708⟩,
  ⟨5205688,5407384⟩,
  ⟨5204325,5406064⟩,
  ⟨5202967,5404748⟩,
  ⟨5201613,5403437⟩,
  ⟨5200264,5402131⟩,
  ⟨5198920,5400829⟩,
  ⟨5197580,5399531⟩,
  ⟨5196244,5398238⟩,
  ⟨5194913,5396949⟩,
  ⟨5193587,5395665⟩,
  ⟨5192264,5394385⟩,
  ⟨5190946,5393109⟩,
  ⟨5189633,5391837⟩,
  ⟨5188324,5390569⟩,
  ⟨5187019,5389306⟩,
  ⟨5185718,5388047⟩,
  ⟨5184422,5386792⟩
]

theorem screenA387000Block00256_00288 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00256 screenA387000Boundary00288 screenA387000Rows00256_00288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 256 screenA387000Rows00256_00288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows00288_00320 : List CellEndpoint := [
  ⟨5183129,5385541⟩,
  ⟨5181841,5384294⟩,
  ⟨5180557,5383051⟩,
  ⟨5179277,5381812⟩,
  ⟨5178002,5380577⟩,
  ⟨5176730,5379346⟩,
  ⟨5175462,5378119⟩,
  ⟨5174198,5376896⟩,
  ⟨5172939,5375677⟩,
  ⟨5171683,5374461⟩,
  ⟨5170431,5373250⟩,
  ⟨5169183,5372042⟩,
  ⟨5167939,5370838⟩,
  ⟨5166699,5369638⟩,
  ⟨5165462,5368441⟩,
  ⟨5164230,5367249⟩,
  ⟨5163001,5366060⟩,
  ⟨5161776,5364874⟩,
  ⟨5160554,5363692⟩,
  ⟨5159336,5362514⟩,
  ⟨5158122,5361340⟩,
  ⟨5156912,5360169⟩,
  ⟨5155705,5359001⟩,
  ⟨5154502,5357837⟩,
  ⟨5153303,5356677⟩,
  ⟨5152107,5355520⟩,
  ⟨5150914,5354366⟩,
  ⟨5149726,5353216⟩,
  ⟨5148540,5352069⟩,
  ⟨5147358,5350926⟩,
  ⟨5146180,5349786⟩,
  ⟨5145005,5348650⟩
]

theorem screenA387000Block00288_00320 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00288 screenA387000Boundary00320 screenA387000Rows00288_00320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 288 screenA387000Rows00288_00320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows00320_00352 : List CellEndpoint := [
  ⟨5143833,5347516⟩,
  ⟨5142665,5346386⟩,
  ⟨5141500,5345260⟩,
  ⟨5140339,5344136⟩,
  ⟨5139181,5343016⟩,
  ⟨5138026,5341899⟩,
  ⟨5136874,5340786⟩,
  ⟨5135726,5339675⟩,
  ⟨5134581,5338568⟩,
  ⟨5133439,5337464⟩,
  ⟨5132301,5336363⟩,
  ⟨5131165,5335265⟩,
  ⟨5130033,5334170⟩,
  ⟨5128904,5333078⟩,
  ⟨5127778,5331990⟩,
  ⟨5126656,5330904⟩,
  ⟨5125536,5329822⟩,
  ⟨5124420,5328742⟩,
  ⟨5123306,5327666⟩,
  ⟨5122196,5326592⟩,
  ⟨5121088,5325521⟩,
  ⟨5119984,5324454⟩,
  ⟨5118883,5323389⟩,
  ⟨5117784,5322327⟩,
  ⟨5116689,5321268⟩,
  ⟨5115597,5320212⟩,
  ⟨5114507,5319159⟩,
  ⟨5113420,5318109⟩,
  ⟨5112337,5317061⟩,
  ⟨5111256,5316016⟩,
  ⟨5110178,5314974⟩,
  ⟨5109103,5313935⟩
]

theorem screenA387000Block00320_00352 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00320 screenA387000Boundary00352 screenA387000Rows00320_00352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 320 screenA387000Rows00320_00352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows00352_00384 : List CellEndpoint := [
  ⟨5108031,5312899⟩,
  ⟨5106961,5311865⟩,
  ⟨5105895,5310834⟩,
  ⟨5104831,5309806⟩,
  ⟨5103770,5308781⟩,
  ⟨5102712,5307758⟩,
  ⟨5101656,5306738⟩,
  ⟨5100603,5305720⟩,
  ⟨5099553,5304706⟩,
  ⟨5098506,5303693⟩,
  ⟨5097461,5302684⟩,
  ⟨5096419,5301677⟩,
  ⟨5095380,5300673⟩,
  ⟨5094343,5299671⟩,
  ⟨5093309,5298672⟩,
  ⟨5092278,5297675⟩,
  ⟨5091249,5296681⟩,
  ⟨5090223,5295689⟩,
  ⟨5089199,5294700⟩,
  ⟨5088178,5293714⟩,
  ⟨5087159,5292730⟩,
  ⟨5086143,5291748⟩,
  ⟨5085130,5290769⟩,
  ⟨5084119,5289792⟩,
  ⟨5083111,5288818⟩,
  ⟨5082105,5287846⟩,
  ⟨5081101,5286876⟩,
  ⟨5080100,5285909⟩,
  ⟨5079101,5284945⟩,
  ⟨5078105,5283982⟩,
  ⟨5077111,5283022⟩,
  ⟨5076120,5282065⟩
]

theorem screenA387000Block00352_00384 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00352 screenA387000Boundary00384 screenA387000Rows00352_00384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 352 screenA387000Rows00352_00384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows00384_00416 : List CellEndpoint := [
  ⟨5075131,5281110⟩,
  ⟨5074145,5280157⟩,
  ⟨5073160,5279206⟩,
  ⟨5072179,5278258⟩,
  ⟨5071199,5277312⟩,
  ⟨5070222,5276368⟩,
  ⟨5069247,5275426⟩,
  ⟨5068275,5274487⟩,
  ⟨5067304,5273550⟩,
  ⟨5066337,5272615⟩,
  ⟨5065371,5271683⟩,
  ⟨5064408,5270752⟩,
  ⟨5063446,5269824⟩,
  ⟨5062488,5268898⟩,
  ⟨5061531,5267974⟩,
  ⟨5060577,5267053⟩,
  ⟨5059624,5266133⟩,
  ⟨5058675,5265216⟩,
  ⟨5057727,5264301⟩,
  ⟨5056781,5263388⟩,
  ⟨5055838,5262477⟩,
  ⟨5054897,5261568⟩,
  ⟨5053957,5260661⟩,
  ⟨5053021,5259757⟩,
  ⟨5052086,5258854⟩,
  ⟨5051153,5257953⟩,
  ⟨5050222,5257055⟩,
  ⟨5049294,5256159⟩,
  ⟨5048368,5255264⟩,
  ⟨5047443,5254372⟩,
  ⟨5046521,5253481⟩,
  ⟨5045601,5252593⟩
]

theorem screenA387000Block00384_00416 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00384 screenA387000Boundary00416 screenA387000Rows00384_00416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 384 screenA387000Rows00384_00416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows00416_00448 : List CellEndpoint := [
  ⟨5044683,5251707⟩,
  ⟨5043767,5250822⟩,
  ⟨5042853,5249940⟩,
  ⟨5041941,5249060⟩,
  ⟨5041031,5248181⟩,
  ⟨5040123,5247305⟩,
  ⟨5039217,5246430⟩,
  ⟨5038313,5245558⟩,
  ⟨5037411,5244687⟩,
  ⟨5036511,5243818⟩,
  ⟨5035612,5242951⟩,
  ⟨5034716,5242086⟩,
  ⟨5033822,5241223⟩,
  ⟨5032930,5240362⟩,
  ⟨5032039,5239503⟩,
  ⟨5031151,5238645⟩,
  ⟨5030264,5237790⟩,
  ⟨5029380,5236936⟩,
  ⟨5028497,5236084⟩,
  ⟨5027616,5235234⟩,
  ⟨5026737,5234386⟩,
  ⟨5025860,5233539⟩,
  ⟨5024985,5232694⟩,
  ⟨5024112,5231852⟩,
  ⟨5023240,5231011⟩,
  ⟨5022370,5230171⟩,
  ⟨5021502,5229334⟩,
  ⟨5020636,5228498⟩,
  ⟨5019772,5227664⟩,
  ⟨5018910,5226832⟩,
  ⟨5018049,5226001⟩,
  ⟨5017190,5225173⟩
]

theorem screenA387000Block00416_00448 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00416 screenA387000Boundary00448 screenA387000Rows00416_00448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 416 screenA387000Rows00416_00448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows00448_00480 : List CellEndpoint := [
  ⟨5016333,5224346⟩,
  ⟨5015478,5223520⟩,
  ⟨5014624,5222697⟩,
  ⟨5013772,5221875⟩,
  ⟨5012922,5221055⟩,
  ⟨5012074,5220236⟩,
  ⟨5011227,5219420⟩,
  ⟨5010382,5218604⟩,
  ⟨5009539,5217791⟩,
  ⟨5008698,5216979⟩,
  ⟨5007858,5216169⟩,
  ⟨5007020,5215361⟩,
  ⟨5006184,5214554⟩,
  ⟨5005349,5213749⟩,
  ⟨5004516,5212945⟩,
  ⟨5003685,5212143⟩,
  ⟨5002855,5211343⟩,
  ⟨5002027,5210544⟩,
  ⟨5001200,5209747⟩,
  ⟨5000376,5208951⟩,
  ⟨4999553,5208158⟩,
  ⟨4998731,5207365⟩,
  ⟨4997911,5206574⟩,
  ⟨4997093,5205785⟩,
  ⟨4996276,5204998⟩,
  ⟨4995461,5204211⟩,
  ⟨4994648,5203427⟩,
  ⟨4993836,5202644⟩,
  ⟨4993026,5201862⟩,
  ⟨4992217,5201083⟩,
  ⟨4991410,5200304⟩,
  ⟨4990605,5199527⟩
]

theorem screenA387000Block00448_00480 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00448 screenA387000Boundary00480 screenA387000Rows00448_00480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 448 screenA387000Rows00448_00480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows00480_00512 : List CellEndpoint := [
  ⟨4989801,5198752⟩,
  ⟨4988998,5197978⟩,
  ⟨4988197,5197206⟩,
  ⟨4987398,5196435⟩,
  ⟨4986600,5195665⟩,
  ⟨4985804,5194897⟩,
  ⟨4985009,5194131⟩,
  ⟨4984216,5193366⟩,
  ⟨4983424,5192603⟩,
  ⟨4982634,5191841⟩,
  ⟨4981845,5191080⟩,
  ⟨4981057,5190321⟩,
  ⟨4980272,5189563⟩,
  ⟨4979487,5188807⟩,
  ⟨4978704,5188052⟩,
  ⟨4977923,5187299⟩,
  ⟨4977143,5186547⟩,
  ⟨4976365,5185796⟩,
  ⟨4975588,5185047⟩,
  ⟨4974812,5184299⟩,
  ⟨4974038,5183553⟩,
  ⟨4973265,5182808⟩,
  ⟨4972494,5182064⟩,
  ⟨4971724,5181322⟩,
  ⟨4970956,5180581⟩,
  ⟨4970188,5179842⟩,
  ⟨4969423,5179103⟩,
  ⟨4968659,5178367⟩,
  ⟨4967896,5177631⟩,
  ⟨4967134,5176897⟩,
  ⟨4966374,5176165⟩,
  ⟨4965615,5175433⟩
]

theorem screenA387000Block00480_00512 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00480 screenA387000Boundary00512 screenA387000Rows00480_00512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 480 screenA387000Rows00480_00512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows00000_00064 : List CellEndpoint := screenA387000Rows00000_00032++screenA387000Rows00032_00064
theorem screenA387000Block00000_00064 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00000 screenA387000Boundary00064 screenA387000Rows00000_00064 :=
  screenA387000Block00000_00032.append screenA387000Block00032_00064

def screenA387000Rows00064_00128 : List CellEndpoint := screenA387000Rows00064_00096++screenA387000Rows00096_00128
theorem screenA387000Block00064_00128 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00064 screenA387000Boundary00128 screenA387000Rows00064_00128 :=
  screenA387000Block00064_00096.append screenA387000Block00096_00128

def screenA387000Rows00000_00128 : List CellEndpoint := screenA387000Rows00000_00064++screenA387000Rows00064_00128
theorem screenA387000Block00000_00128 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00000 screenA387000Boundary00128 screenA387000Rows00000_00128 :=
  screenA387000Block00000_00064.append screenA387000Block00064_00128

def screenA387000Rows00128_00192 : List CellEndpoint := screenA387000Rows00128_00160++screenA387000Rows00160_00192
theorem screenA387000Block00128_00192 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00128 screenA387000Boundary00192 screenA387000Rows00128_00192 :=
  screenA387000Block00128_00160.append screenA387000Block00160_00192

def screenA387000Rows00192_00256 : List CellEndpoint := screenA387000Rows00192_00224++screenA387000Rows00224_00256
theorem screenA387000Block00192_00256 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00192 screenA387000Boundary00256 screenA387000Rows00192_00256 :=
  screenA387000Block00192_00224.append screenA387000Block00224_00256

def screenA387000Rows00128_00256 : List CellEndpoint := screenA387000Rows00128_00192++screenA387000Rows00192_00256
theorem screenA387000Block00128_00256 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00128 screenA387000Boundary00256 screenA387000Rows00128_00256 :=
  screenA387000Block00128_00192.append screenA387000Block00192_00256

def screenA387000Rows00000_00256 : List CellEndpoint := screenA387000Rows00000_00128++screenA387000Rows00128_00256
theorem screenA387000Block00000_00256 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00000 screenA387000Boundary00256 screenA387000Rows00000_00256 :=
  screenA387000Block00000_00128.append screenA387000Block00128_00256

def screenA387000Rows00256_00320 : List CellEndpoint := screenA387000Rows00256_00288++screenA387000Rows00288_00320
theorem screenA387000Block00256_00320 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00256 screenA387000Boundary00320 screenA387000Rows00256_00320 :=
  screenA387000Block00256_00288.append screenA387000Block00288_00320

def screenA387000Rows00320_00384 : List CellEndpoint := screenA387000Rows00320_00352++screenA387000Rows00352_00384
theorem screenA387000Block00320_00384 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00320 screenA387000Boundary00384 screenA387000Rows00320_00384 :=
  screenA387000Block00320_00352.append screenA387000Block00352_00384

def screenA387000Rows00256_00384 : List CellEndpoint := screenA387000Rows00256_00320++screenA387000Rows00320_00384
theorem screenA387000Block00256_00384 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00256 screenA387000Boundary00384 screenA387000Rows00256_00384 :=
  screenA387000Block00256_00320.append screenA387000Block00320_00384

def screenA387000Rows00384_00448 : List CellEndpoint := screenA387000Rows00384_00416++screenA387000Rows00416_00448
theorem screenA387000Block00384_00448 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00384 screenA387000Boundary00448 screenA387000Rows00384_00448 :=
  screenA387000Block00384_00416.append screenA387000Block00416_00448

def screenA387000Rows00448_00512 : List CellEndpoint := screenA387000Rows00448_00480++screenA387000Rows00480_00512
theorem screenA387000Block00448_00512 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00448 screenA387000Boundary00512 screenA387000Rows00448_00512 :=
  screenA387000Block00448_00480.append screenA387000Block00480_00512

def screenA387000Rows00384_00512 : List CellEndpoint := screenA387000Rows00384_00448++screenA387000Rows00448_00512
theorem screenA387000Block00384_00512 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00384 screenA387000Boundary00512 screenA387000Rows00384_00512 :=
  screenA387000Block00384_00448.append screenA387000Block00448_00512

def screenA387000Rows00256_00512 : List CellEndpoint := screenA387000Rows00256_00384++screenA387000Rows00384_00512
theorem screenA387000Block00256_00512 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00256 screenA387000Boundary00512 screenA387000Rows00256_00512 :=
  screenA387000Block00256_00384.append screenA387000Block00384_00512

def screenA387000Rows00000_00512 : List CellEndpoint := screenA387000Rows00000_00256++screenA387000Rows00256_00512
theorem screenA387000Block00000_00512 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00000 screenA387000Boundary00512 screenA387000Rows00000_00512 :=
  screenA387000Block00000_00256.append screenA387000Block00256_00512

end V8.RealModel.ScreenGrid
