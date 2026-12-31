import V8Math.ScreenB592400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB592400Rows00000_00032 : List CellEndpoint := [
  ⟨7059601,8000000⟩,
  ⟨6864355,7210715⟩,
  ⟨6747626,7019518⟩,
  ⟨6663616,6905313⟩,
  ⟨6597747,6823168⟩,
  ⟨6543456,6758792⟩,
  ⟨6497214,6705752⟩,
  ⟨6456902,6660591⟩,
  ⟨6421143,6621232⟩,
  ⟨6388993,6586328⟩,
  ⟨6359777,6554954⟩,
  ⟨6332991,6526449⟩,
  ⟨6308255,6500321⟩,
  ⟨6285271,6476196⟩,
  ⟨6263800,6453784⟩,
  ⟨6243652,6432851⟩,
  ⟨6224668,6413210⟩,
  ⟨6206720,6394708⟩,
  ⟨6189696,6377217⟩,
  ⟨6173505,6360629⟩,
  ⟨6158066,6344854⟩,
  ⟨6143311,6329815⟩,
  ⟨6129180,6315443⟩,
  ⟨6115622,6301680⟩,
  ⟨6102590,6288477⟩,
  ⟨6090045,6275788⟩,
  ⟨6077949,6263573⟩,
  ⟨6066272,6251798⟩,
  ⟨6054985,6240431⟩,
  ⟨6044061,6229445⟩,
  ⟨6033477,6218813⟩,
  ⟨6023213,6208513⟩
]

theorem screenB592400Block00000_00032 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00000 screenB592400Boundary00032 screenB592400Rows00000_00032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 0 screenB592400Rows00000_00032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows00032_00064 : List CellEndpoint := [
  ⟨6013248,6198525⟩,
  ⟨6003566,6188829⟩,
  ⟨5994151,6179410⟩,
  ⟨5984987,6170250⟩,
  ⟨5976061,6161335⟩,
  ⟨5967362,6152654⟩,
  ⟨5958876,6144192⟩,
  ⟨5950595,6135940⟩,
  ⟨5942507,6127886⟩,
  ⟨5934605,6120021⟩,
  ⟨5926878,6112337⟩,
  ⟨5919320,6104825⟩,
  ⟨5911923,6097477⟩,
  ⟨5904680,6090286⟩,
  ⟨5897585,6083245⟩,
  ⟨5890631,6076348⟩,
  ⟨5883813,6069589⟩,
  ⟨5877125,6062962⟩,
  ⟨5870563,6056463⟩,
  ⟨5864122,6050085⟩,
  ⟨5857796,6043826⟩,
  ⟨5851583,6037680⟩,
  ⟨5845477,6031642⟩,
  ⟨5839476,6025710⟩,
  ⟨5833575,6019880⟩,
  ⟨5827772,6014147⟩,
  ⟨5822062,6008509⟩,
  ⟨5816443,6002963⟩,
  ⟨5810911,5997505⟩,
  ⟨5805465,5992132⟩,
  ⟨5800102,5986843⟩,
  ⟨5794818,5981634⟩
]

theorem screenB592400Block00032_00064 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00032 screenB592400Boundary00064 screenB592400Rows00032_00064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 32 screenB592400Rows00032_00064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows00064_00096 : List CellEndpoint := [
  ⟨5789611,5976502⟩,
  ⟨5784480,5971446⟩,
  ⟨5779422,5966464⟩,
  ⟨5774434,5961552⟩,
  ⟨5769516,5956709⟩,
  ⟨5764664,5951934⟩,
  ⟨5759877,5947223⟩,
  ⟨5755154,5942576⟩,
  ⟨5750492,5937991⟩,
  ⟨5745890,5933465⟩,
  ⟨5741346,5928998⟩,
  ⟨5736859,5924588⟩,
  ⟨5732428,5920233⟩,
  ⟨5728051,5915932⟩,
  ⟨5723726,5911683⟩,
  ⟨5719453,5907486⟩,
  ⟨5715229,5903339⟩,
  ⟨5711055,5899240⟩,
  ⟨5706928,5895190⟩,
  ⟨5702848,5891186⟩,
  ⟨5698814,5887227⟩,
  ⟨5694824,5883312⟩,
  ⟨5690878,5879441⟩,
  ⟨5686974,5875612⟩,
  ⟨5683112,5871825⟩,
  ⟨5679291,5868078⟩,
  ⟨5675509,5864371⟩,
  ⟨5671766,5860703⟩,
  ⟨5668062,5857072⟩,
  ⟨5664395,5853479⟩,
  ⟨5660764,5849922⟩,
  ⟨5657170,5846401⟩
]

theorem screenB592400Block00064_00096 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00064 screenB592400Boundary00096 screenB592400Rows00064_00096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 64 screenB592400Rows00064_00096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows00096_00128 : List CellEndpoint := [
  ⟨5653610,5842915⟩,
  ⟨5650085,5839462⟩,
  ⟨5646594,5836044⟩,
  ⟨5643135,5832658⟩,
  ⟨5639710,5829304⟩,
  ⟨5636316,5825982⟩,
  ⟨5632953,5822691⟩,
  ⟨5629620,5819430⟩,
  ⟨5626318,5816199⟩,
  ⟨5623046,5812997⟩,
  ⟨5619802,5809824⟩,
  ⟨5616587,5806679⟩,
  ⟨5613399,5803562⟩,
  ⟨5610239,5800472⟩,
  ⟨5607106,5797409⟩,
  ⟨5604000,5794372⟩,
  ⟨5600919,5791360⟩,
  ⟨5597864,5788374⟩,
  ⟨5594835,5785413⟩,
  ⟨5591829,5782476⟩,
  ⟨5588849,5779563⟩,
  ⟨5585892,5776674⟩,
  ⟨5582958,5773808⟩,
  ⟨5580048,5770965⟩,
  ⟨5577160,5768145⟩,
  ⟨5574295,5765346⟩,
  ⟨5571452,5762570⟩,
  ⟨5568630,5759814⟩,
  ⟨5565830,5757080⟩,
  ⟨5563051,5754367⟩,
  ⟨5560292,5751674⟩,
  ⟨5557554,5749001⟩
]

theorem screenB592400Block00096_00128 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00096 screenB592400Boundary00128 screenB592400Rows00096_00128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 96 screenB592400Rows00096_00128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows00128_00160 : List CellEndpoint := [
  ⟨5554836,5746348⟩,
  ⟨5552137,5743714⟩,
  ⟨5549458,5741100⟩,
  ⟨5546799,5738504⟩,
  ⟨5544158,5735927⟩,
  ⟨5541535,5733369⟩,
  ⟨5538931,5730828⟩,
  ⟨5536346,5728306⟩,
  ⟨5533778,5725801⟩,
  ⟨5531227,5723313⟩,
  ⟨5528694,5720843⟩,
  ⟨5526178,5718389⟩,
  ⟨5523679,5715952⟩,
  ⟨5521196,5713531⟩,
  ⟨5518730,5711126⟩,
  ⟨5516279,5708738⟩,
  ⟨5513845,5706365⟩,
  ⟨5511427,5704007⟩,
  ⟨5509024,5701665⟩,
  ⟨5506636,5699338⟩,
  ⟨5504264,5697026⟩,
  ⟨5501906,5694728⟩,
  ⟨5499563,5692445⟩,
  ⟨5497235,5690177⟩,
  ⟨5494921,5687922⟩,
  ⟨5492621,5685681⟩,
  ⟨5490335,5683454⟩,
  ⟨5488063,5681241⟩,
  ⟨5485805,5679041⟩,
  ⟨5483560,5676855⟩,
  ⟨5481328,5674681⟩,
  ⟨5479110,5672521⟩
]

theorem screenB592400Block00128_00160 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00128 screenB592400Boundary00160 screenB592400Rows00128_00160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 128 screenB592400Rows00128_00160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows00160_00192 : List CellEndpoint := [
  ⟨5476904,5670373⟩,
  ⟨5474712,5668238⟩,
  ⟨5472532,5666115⟩,
  ⟨5470364,5664005⟩,
  ⟨5468209,5661906⟩,
  ⟨5466066,5659820⟩,
  ⟨5463935,5657746⟩,
  ⟨5461817,5655683⟩,
  ⟨5459710,5653632⟩,
  ⟨5457614,5651593⟩,
  ⟨5455530,5649565⟩,
  ⟨5453458,5647548⟩,
  ⟨5451397,5645542⟩,
  ⟨5449347,5643547⟩,
  ⟨5447308,5641563⟩,
  ⟨5445280,5639590⟩,
  ⟨5443263,5637627⟩,
  ⟨5441256,5635675⟩,
  ⟨5439260,5633733⟩,
  ⟨5437274,5631801⟩,
  ⟨5435299,5629880⟩,
  ⟨5433334,5627968⟩,
  ⟨5431379,5626067⟩,
  ⟨5429434,5624175⟩,
  ⟨5427499,5622293⟩,
  ⟨5425574,5620421⟩,
  ⟨5423658,5618558⟩,
  ⟨5421752,5616704⟩,
  ⟨5419856,5614860⟩,
  ⟨5417968,5613025⟩,
  ⟨5416090,5611199⟩,
  ⟨5414222,5609383⟩
]

theorem screenB592400Block00160_00192 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00160 screenB592400Boundary00192 screenB592400Rows00160_00192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 160 screenB592400Rows00160_00192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows00192_00224 : List CellEndpoint := [
  ⟨5412362,5607575⟩,
  ⟨5410512,5605776⟩,
  ⟨5408670,5603985⟩,
  ⟨5406837,5602204⟩,
  ⟨5405013,5600431⟩,
  ⟨5403198,5598666⟩,
  ⟨5401391,5596910⟩,
  ⟨5399593,5595162⟩,
  ⟨5397803,5593423⟩,
  ⟨5396021,5591692⟩,
  ⟨5394248,5589968⟩,
  ⟨5392483,5588253⟩,
  ⟨5390726,5586546⟩,
  ⟨5388977,5584846⟩,
  ⟨5387236,5583155⟩,
  ⟨5385502,5581471⟩,
  ⟨5383777,5579794⟩,
  ⟨5382059,5578126⟩,
  ⟨5380349,5576464⟩,
  ⟨5378647,5574810⟩,
  ⟨5376952,5573164⟩,
  ⟨5375264,5571525⟩,
  ⟨5373584,5569893⟩,
  ⟨5371911,5568268⟩,
  ⟨5370245,5566650⟩,
  ⟨5368587,5565040⟩,
  ⟨5366936,5563436⟩,
  ⟨5365291,5561839⟩,
  ⟨5363654,5560249⟩,
  ⟨5362024,5558666⟩,
  ⟨5360400,5557090⟩,
  ⟨5358783,5555520⟩
]

theorem screenB592400Block00192_00224 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00192 screenB592400Boundary00224 screenB592400Rows00192_00224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 192 screenB592400Rows00192_00224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows00224_00256 : List CellEndpoint := [
  ⟨5357173,5553957⟩,
  ⟨5355570,5552400⟩,
  ⟨5353973,5550850⟩,
  ⟨5352383,5549306⟩,
  ⟨5350800,5547769⟩,
  ⟨5349223,5546238⟩,
  ⟨5347652,5544713⟩,
  ⟨5346088,5543195⟩,
  ⟨5344530,5541683⟩,
  ⟨5342978,5540176⟩,
  ⟨5341432,5538676⟩,
  ⟨5339893,5537182⟩,
  ⟨5338359,5535694⟩,
  ⟨5336832,5534212⟩,
  ⟨5335311,5532735⟩,
  ⟨5333795,5531265⟩,
  ⟨5332286,5529800⟩,
  ⟨5330782,5528341⟩,
  ⟨5329284,5526888⟩,
  ⟨5327792,5525440⟩,
  ⟨5326306,5523998⟩,
  ⟨5324825,5522561⟩,
  ⟨5323350,5521130⟩,
  ⟨5321881,5519705⟩,
  ⟨5320417,5518284⟩,
  ⟨5318958,5516869⟩,
  ⟨5317505,5515460⟩,
  ⟨5316058,5514056⟩,
  ⟨5314616,5512657⟩,
  ⟨5313179,5511263⟩,
  ⟨5311747,5509874⟩,
  ⟨5310321,5508491⟩
]

theorem screenB592400Block00224_00256 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00224 screenB592400Boundary00256 screenB592400Rows00224_00256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 224 screenB592400Rows00224_00256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows00256_00288 : List CellEndpoint := [
  ⟨5308899,5507113⟩,
  ⟨5307483,5505739⟩,
  ⟨5306073,5504371⟩,
  ⟨5304667,5503008⟩,
  ⟨5303266,5501649⟩,
  ⟨5301870,5500296⟩,
  ⟨5300479,5498947⟩,
  ⟨5299094,5497603⟩,
  ⟨5297713,5496264⟩,
  ⟨5296337,5494930⟩,
  ⟨5294965,5493600⟩,
  ⟨5293599,5492276⟩,
  ⟨5292237,5490955⟩,
  ⟨5290880,5489640⟩,
  ⟨5289528,5488329⟩,
  ⟨5288180,5487022⟩,
  ⟨5286837,5485720⟩,
  ⟨5285499,5484423⟩,
  ⟨5284165,5483130⟩,
  ⟨5282836,5481841⟩,
  ⟨5281511,5480557⟩,
  ⟨5280191,5479277⟩,
  ⟨5278875,5478002⟩,
  ⟨5277563,5476731⟩,
  ⟨5276256,5475464⟩,
  ⟨5274953,5474201⟩,
  ⟨5273655,5472943⟩,
  ⟨5272361,5471689⟩,
  ⟨5271071,5470439⟩,
  ⟨5269785,5469193⟩,
  ⟨5268504,5467951⟩,
  ⟨5267226,5466713⟩
]

theorem screenB592400Block00256_00288 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00256 screenB592400Boundary00288 screenB592400Rows00256_00288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 256 screenB592400Rows00256_00288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows00288_00320 : List CellEndpoint := [
  ⟨5265953,5465479⟩,
  ⟨5264684,5464249⟩,
  ⟨5263419,5463024⟩,
  ⟨5262158,5461802⟩,
  ⟨5260901,5460584⟩,
  ⟨5259648,5459370⟩,
  ⟨5258399,5458160⟩,
  ⟨5257154,5456954⟩,
  ⟨5255913,5455751⟩,
  ⟨5254676,5454553⟩,
  ⟨5253442,5453358⟩,
  ⟨5252213,5452167⟩,
  ⟨5250987,5450980⟩,
  ⟨5249765,5449796⟩,
  ⟨5248547,5448616⟩,
  ⟨5247333,5447440⟩,
  ⟨5246122,5446267⟩,
  ⟨5244915,5445098⟩,
  ⟨5243712,5443933⟩,
  ⟨5242513,5442771⟩,
  ⟨5241317,5441613⟩,
  ⟨5240124,5440458⟩,
  ⟨5238936,5439307⟩,
  ⟨5237750,5438159⟩,
  ⟨5236569,5437015⟩,
  ⟨5235391,5435874⟩,
  ⟨5234216,5434736⟩,
  ⟨5233045,5433602⟩,
  ⟨5231877,5432471⟩,
  ⟨5230713,5431344⟩,
  ⟨5229552,5430220⟩,
  ⟨5228395,5429099⟩
]

theorem screenB592400Block00288_00320 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00288 screenB592400Boundary00320 screenB592400Rows00288_00320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 288 screenB592400Rows00288_00320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows00320_00352 : List CellEndpoint := [
  ⟨5227240,5427982⟩,
  ⟨5226090,5426868⟩,
  ⟨5224942,5425757⟩,
  ⟨5223798,5424649⟩,
  ⟨5222658,5423545⟩,
  ⟨5221520,5422443⟩,
  ⟨5220386,5421345⟩,
  ⟨5219255,5420250⟩,
  ⟨5218127,5419158⟩,
  ⟨5217002,5418070⟩,
  ⟨5215881,5416984⟩,
  ⟨5214763,5415902⟩,
  ⟨5213647,5414822⟩,
  ⟨5212535,5413746⟩,
  ⟨5211426,5412673⟩,
  ⟨5210321,5411602⟩,
  ⟨5209218,5410535⟩,
  ⟨5208118,5409470⟩,
  ⟨5207021,5408409⟩,
  ⟨5205928,5407350⟩,
  ⟨5204837,5406295⟩,
  ⟨5203749,5405242⟩,
  ⟨5202665,5404192⟩,
  ⟨5201583,5403146⟩,
  ⟨5200504,5402101⟩,
  ⟨5199428,5401060⟩,
  ⟨5198355,5400022⟩,
  ⟨5197285,5398986⟩,
  ⟨5196218,5397954⟩,
  ⟨5195153,5396924⟩,
  ⟨5194092,5395896⟩,
  ⟨5193033,5394872⟩
]

theorem screenB592400Block00320_00352 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00320 screenB592400Boundary00352 screenB592400Rows00320_00352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 320 screenB592400Rows00320_00352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows00352_00384 : List CellEndpoint := [
  ⟨5191977,5393850⟩,
  ⟨5190924,5392831⟩,
  ⟨5189873,5391815⟩,
  ⟨5188825,5390801⟩,
  ⟨5187780,5389790⟩,
  ⟨5186738,5388782⟩,
  ⟨5185699,5387776⟩,
  ⟨5184662,5386773⟩,
  ⟨5183628,5385773⟩,
  ⟨5182596,5384775⟩,
  ⟨5181568,5383780⟩,
  ⟨5180541,5382787⟩,
  ⟨5179518,5381797⟩,
  ⟨5178497,5380809⟩,
  ⟨5177479,5379824⟩,
  ⟨5176463,5378842⟩,
  ⟨5175450,5377862⟩,
  ⟨5174439,5376884⟩,
  ⟨5173431,5375909⟩,
  ⟨5172426,5374937⟩,
  ⟨5171422,5373966⟩,
  ⟨5170422,5372999⟩,
  ⟨5169424,5372034⟩,
  ⟨5168428,5371071⟩,
  ⟨5167435,5370110⟩,
  ⟨5166445,5369152⟩,
  ⟨5165457,5368197⟩,
  ⟨5164471,5367243⟩,
  ⟨5163487,5366292⟩,
  ⟨5162506,5365344⟩,
  ⟨5161528,5364397⟩,
  ⟨5160552,5363453⟩
]

theorem screenB592400Block00352_00384 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00352 screenB592400Boundary00384 screenB592400Rows00352_00384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 352 screenB592400Rows00352_00384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows00384_00416 : List CellEndpoint := [
  ⟨5159578,5362512⟩,
  ⟨5158606,5361572⟩,
  ⟨5157637,5360635⟩,
  ⟨5156671,5359701⟩,
  ⟨5155706,5358768⟩,
  ⟨5154744,5357838⟩,
  ⟨5153784,5356910⟩,
  ⟨5152827,5355984⟩,
  ⟨5151871,5355060⟩,
  ⟨5150918,5354139⟩,
  ⟨5149967,5353220⟩,
  ⟨5149019,5352303⟩,
  ⟨5148073,5351388⟩,
  ⟨5147128,5350475⟩,
  ⟨5146187,5349564⟩,
  ⟨5145247,5348656⟩,
  ⟨5144309,5347750⟩,
  ⟨5143374,5346846⟩,
  ⟨5142441,5345944⟩,
  ⟨5141510,5345044⟩,
  ⟨5140581,5344146⟩,
  ⟨5139654,5343250⟩,
  ⟨5138730,5342356⟩,
  ⟨5137807,5341465⟩,
  ⟨5136887,5340575⟩,
  ⟨5135969,5339687⟩,
  ⟨5135052,5338802⟩,
  ⟨5134138,5337918⟩,
  ⟨5133226,5337037⟩,
  ⟨5132316,5336157⟩,
  ⟨5131408,5335280⟩,
  ⟨5130502,5334404⟩
]

theorem screenB592400Block00384_00416 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00384 screenB592400Boundary00416 screenB592400Rows00384_00416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 384 screenB592400Rows00384_00416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows00416_00448 : List CellEndpoint := [
  ⟨5129598,5333531⟩,
  ⟨5128696,5332659⟩,
  ⟨5127797,5331789⟩,
  ⟨5126899,5330922⟩,
  ⟨5126003,5330056⟩,
  ⟨5125109,5329192⟩,
  ⟨5124217,5328330⟩,
  ⟨5123327,5327470⟩,
  ⟨5122439,5326612⟩,
  ⟨5121553,5325756⟩,
  ⟨5120669,5324901⟩,
  ⟨5119786,5324049⟩,
  ⟨5118906,5323198⟩,
  ⟨5118028,5322350⟩,
  ⟨5117151,5321503⟩,
  ⟨5116277,5320658⟩,
  ⟨5115404,5319814⟩,
  ⟨5114533,5318973⟩,
  ⟨5113664,5318133⟩,
  ⟨5112797,5317296⟩,
  ⟨5111932,5316460⟩,
  ⟨5111068,5315626⟩,
  ⟨5110206,5314793⟩,
  ⟨5109347,5313963⟩,
  ⟨5108489,5313134⟩,
  ⟨5107633,5312307⟩,
  ⟨5106778,5311481⟩,
  ⟨5105926,5310658⟩,
  ⟨5105075,5309836⟩,
  ⟨5104226,5309016⟩,
  ⟨5103379,5308197⟩,
  ⟨5102533,5307381⟩
]

theorem screenB592400Block00416_00448 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00416 screenB592400Boundary00448 screenB592400Rows00416_00448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 416 screenB592400Rows00416_00448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows00448_00480 : List CellEndpoint := [
  ⟨5101689,5306566⟩,
  ⟨5100848,5305752⟩,
  ⟨5100007,5304941⟩,
  ⟨5099169,5304131⟩,
  ⟨5098332,5303323⟩,
  ⟨5097497,5302516⟩,
  ⟨5096664,5301711⟩,
  ⟨5095832,5300908⟩,
  ⟨5095002,5300106⟩,
  ⟨5094174,5299307⟩,
  ⟨5093347,5298508⟩,
  ⟨5092522,5297712⟩,
  ⟨5091699,5296916⟩,
  ⟨5090877,5296123⟩,
  ⟨5090058,5295331⟩,
  ⟨5089239,5294541⟩,
  ⟨5088423,5293752⟩,
  ⟨5087608,5292965⟩,
  ⟨5086794,5292180⟩,
  ⟨5085982,5291396⟩,
  ⟨5085172,5290614⟩,
  ⟨5084364,5289833⟩,
  ⟨5083557,5289054⟩,
  ⟨5082751,5288276⟩,
  ⟨5081948,5287500⟩,
  ⟨5081146,5286725⟩,
  ⟨5080345,5285952⟩,
  ⟨5079546,5285181⟩,
  ⟨5078748,5284411⟩,
  ⟨5077952,5283642⟩,
  ⟨5077158,5282875⟩,
  ⟨5076365,5282110⟩
]

theorem screenB592400Block00448_00480 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00448 screenB592400Boundary00480 screenB592400Rows00448_00480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 448 screenB592400Rows00448_00480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows00480_00512 : List CellEndpoint := [
  ⟨5075574,5281346⟩,
  ⟨5074784,5280583⟩,
  ⟨5073996,5279822⟩,
  ⟨5073209,5279063⟩,
  ⟨5072424,5278305⟩,
  ⟨5071640,5277548⟩,
  ⟨5070858,5276793⟩,
  ⟨5070077,5276039⟩,
  ⟨5069298,5275287⟩,
  ⟨5068520,5274536⟩,
  ⟨5067744,5273786⟩,
  ⟨5066969,5273039⟩,
  ⟨5066196,5272292⟩,
  ⟨5065424,5271547⟩,
  ⟨5064653,5270803⟩,
  ⟨5063884,5270061⟩,
  ⟨5063117,5269320⟩,
  ⟨5062350,5268580⟩,
  ⟨5061586,5267842⟩,
  ⟨5060822,5267105⟩,
  ⟨5060061,5266370⟩,
  ⟨5059300,5265636⟩,
  ⟨5058541,5264903⟩,
  ⟨5057783,5264172⟩,
  ⟨5057027,5263442⟩,
  ⟨5056272,5262714⟩,
  ⟨5055519,5261987⟩,
  ⟨5054767,5261261⟩,
  ⟨5054016,5260536⟩,
  ⟨5053267,5259813⟩,
  ⟨5052519,5259091⟩,
  ⟨5051772,5258371⟩
]

theorem screenB592400Block00480_00512 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00480 screenB592400Boundary00512 screenB592400Rows00480_00512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 480 screenB592400Rows00480_00512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows00512_00544 : List CellEndpoint := [
  ⟨5051027,5257651⟩,
  ⟨5050283,5256933⟩,
  ⟨5049540,5256217⟩,
  ⟨5048799,5255501⟩,
  ⟨5048059,5254787⟩,
  ⟨5047321,5254075⟩,
  ⟨5046583,5253363⟩,
  ⟨5045847,5252653⟩,
  ⟨5045113,5251944⟩,
  ⟨5044379,5251237⟩,
  ⟨5043647,5250530⟩,
  ⟨5042917,5249825⟩,
  ⟨5042187,5249121⟩,
  ⟨5041459,5248419⟩,
  ⟨5040732,5247717⟩,
  ⟨5040007,5247017⟩,
  ⟨5039282,5246319⟩,
  ⟨5038559,5245621⟩,
  ⟨5037838,5244925⟩,
  ⟨5037117,5244229⟩,
  ⟨5036398,5243536⟩,
  ⟨5035680,5242843⟩,
  ⟨5034963,5242151⟩,
  ⟨5034248,5241461⟩,
  ⟨5033534,5240772⟩,
  ⟨5032821,5240084⟩,
  ⟨5032109,5239397⟩,
  ⟨5031398,5238712⟩,
  ⟨5030689,5238028⟩,
  ⟨5029981,5237344⟩,
  ⟨5029274,5236663⟩,
  ⟨5028568,5235982⟩
]

theorem screenB592400Block00512_00544 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00512 screenB592400Boundary00544 screenB592400Rows00512_00544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 512 screenB592400Rows00512_00544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows00544_00576 : List CellEndpoint := [
  ⟨5027864,5235302⟩,
  ⟨5027160,5234624⟩,
  ⟨5026458,5233946⟩,
  ⟨5025757,5233270⟩,
  ⟨5025058,5232595⟩,
  ⟨5024359,5231922⟩,
  ⟨5023662,5231249⟩,
  ⟨5022966,5230577⟩,
  ⟨5022271,5229907⟩,
  ⟨5021577,5229238⟩,
  ⟨5020884,5228570⟩,
  ⟨5020192,5227903⟩,
  ⟨5019502,5227237⟩,
  ⟨5018813,5226572⟩,
  ⟨5018125,5225908⟩,
  ⟨5017438,5225246⟩,
  ⟨5016752,5224584⟩,
  ⟨5016067,5223924⟩,
  ⟨5015384,5223265⟩,
  ⟨5014701,5222607⟩,
  ⟨5014020,5221950⟩,
  ⟨5013340,5221294⟩,
  ⟨5012661,5220639⟩,
  ⟨5011983,5219985⟩,
  ⟨5011306,5219332⟩,
  ⟨5010630,5218681⟩,
  ⟨5009956,5218030⟩,
  ⟨5009282,5217380⟩,
  ⟨5008610,5216732⟩,
  ⟨5007938,5216085⟩,
  ⟨5007268,5215438⟩,
  ⟨5006599,5214793⟩
]

theorem screenB592400Block00544_00576 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00544 screenB592400Boundary00576 screenB592400Rows00544_00576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 544 screenB592400Rows00544_00576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows00576_00608 : List CellEndpoint := [
  ⟨5005931,5214149⟩,
  ⟨5005264,5213505⟩,
  ⟨5004598,5212863⟩,
  ⟨5003933,5212222⟩,
  ⟨5003269,5211582⟩,
  ⟨5002606,5210943⟩,
  ⟨5001945,5210305⟩,
  ⟨5001284,5209668⟩,
  ⟨5000624,5209032⟩,
  ⟨4999966,5208397⟩,
  ⟨4999308,5207763⟩,
  ⟨4998652,5207130⟩,
  ⟨4997996,5206498⟩,
  ⟨4997342,5205867⟩,
  ⟨4996688,5205237⟩,
  ⟨4996036,5204608⟩,
  ⟨4995385,5203980⟩,
  ⟨4994734,5203353⟩,
  ⟨4994085,5202727⟩,
  ⟨4993437,5202102⟩,
  ⟨4992790,5201478⟩,
  ⟨4992143,5200855⟩,
  ⟨4991498,5200233⟩,
  ⟨4990854,5199612⟩,
  ⟨4990210,5198992⟩,
  ⟨4989568,5198372⟩,
  ⟨4988927,5197754⟩,
  ⟨4988286,5197137⟩,
  ⟨4987647,5196521⟩,
  ⟨4987009,5195905⟩,
  ⟨4986371,5195291⟩,
  ⟨4985735,5194677⟩
]

theorem screenB592400Block00576_00608 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00576 screenB592400Boundary00608 screenB592400Rows00576_00608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 576 screenB592400Rows00576_00608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows00608_00640 : List CellEndpoint := [
  ⟨4985099,5194065⟩,
  ⟨4984465,5193453⟩,
  ⟨4983831,5192843⟩,
  ⟨4983199,5192233⟩,
  ⟨4982567,5191624⟩,
  ⟨4981937,5191016⟩,
  ⟨4981307,5190409⟩,
  ⟨4980678,5189803⟩,
  ⟨4980050,5189198⟩,
  ⟨4979424,5188594⟩,
  ⟨4978798,5187991⟩,
  ⟨4978173,5187388⟩,
  ⟨4977549,5186787⟩,
  ⟨4976926,5186186⟩,
  ⟨4976303,5185587⟩,
  ⟨4975682,5184988⟩,
  ⟨4975062,5184390⟩,
  ⟨4974442,5183793⟩,
  ⟨4973824,5183197⟩,
  ⟨4973206,5182602⟩,
  ⟨4972590,5182007⟩,
  ⟨4971974,5181414⟩,
  ⟨4971359,5180822⟩,
  ⟨4970745,5180230⟩,
  ⟨4970132,5179639⟩,
  ⟨4969520,5179049⟩,
  ⟨4968909,5178460⟩,
  ⟨4968298,5177872⟩,
  ⟨4967689,5177285⟩,
  ⟨4967080,5176698⟩,
  ⟨4966473,5176113⟩,
  ⟨4965866,5175528⟩
]

theorem screenB592400Block00608_00640 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00608 screenB592400Boundary00640 screenB592400Rows00608_00640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 608 screenB592400Rows00608_00640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows00640_00672 : List CellEndpoint := [
  ⟨4965260,5174944⟩,
  ⟨4964655,5174361⟩,
  ⟨4964050,5173779⟩,
  ⟨4963447,5173197⟩,
  ⟨4962845,5172617⟩,
  ⟨4962243,5172037⟩,
  ⟨4961642,5171458⟩,
  ⟨4961043,5170880⟩,
  ⟨4960444,5170303⟩,
  ⟨4959845,5169727⟩,
  ⟨4959248,5169151⟩,
  ⟨4958652,5168577⟩,
  ⟨4958056,5168003⟩,
  ⟨4957461,5167430⟩,
  ⟨4956867,5166857⟩,
  ⟨4956274,5166286⟩,
  ⟨4955682,5165715⟩,
  ⟨4955091,5165146⟩,
  ⟨4954500,5164577⟩,
  ⟨4953910,5164009⟩,
  ⟨4953321,5163441⟩,
  ⟨4952733,5162875⟩,
  ⟨4952146,5162309⟩,
  ⟨4951560,5161744⟩,
  ⟨4950974,5161180⟩,
  ⟨4950389,5160616⟩,
  ⟨4949805,5160054⟩,
  ⟨4949222,5159492⟩,
  ⟨4948639,5158931⟩,
  ⟨4948058,5158371⟩,
  ⟨4947477,5157811⟩,
  ⟨4946897,5157252⟩
]

theorem screenB592400Block00640_00672 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00640 screenB592400Boundary00672 screenB592400Rows00640_00672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 640 screenB592400Rows00640_00672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows00672_00704 : List CellEndpoint := [
  ⟨4946318,5156695⟩,
  ⟨4945740,5156137⟩,
  ⟨4945162,5155581⟩,
  ⟨4944585,5155025⟩,
  ⟨4944009,5154471⟩,
  ⟨4943434,5153916⟩,
  ⟨4942860,5153363⟩,
  ⟨4942286,5152811⟩,
  ⟨4941713,5152259⟩,
  ⟨4941141,5151708⟩,
  ⟨4940570,5151158⟩,
  ⟨4939999,5150608⟩,
  ⟨4939429,5150059⟩,
  ⟨4938860,5149511⟩,
  ⟨4938292,5148964⟩,
  ⟨4937725,5148417⟩,
  ⟨4937158,5147872⟩,
  ⟨4936592,5147326⟩,
  ⟨4936027,5146782⟩,
  ⟨4935463,5146239⟩,
  ⟨4934899,5145696⟩,
  ⟨4934336,5145154⟩,
  ⟨4933774,5144612⟩,
  ⟨4933212,5144071⟩,
  ⟨4932652,5143532⟩,
  ⟨4932092,5142992⟩,
  ⟨4931533,5142454⟩,
  ⟨4930974,5141916⟩,
  ⟨4930417,5141379⟩,
  ⟨4929860,5140843⟩,
  ⟨4929303,5140307⟩,
  ⟨4928748,5139772⟩
]

theorem screenB592400Block00672_00704 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00672 screenB592400Boundary00704 screenB592400Rows00672_00704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 672 screenB592400Rows00672_00704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows00704_00736 : List CellEndpoint := [
  ⟨4928193,5139238⟩,
  ⟨4927639,5138704⟩,
  ⟨4927086,5138171⟩,
  ⟨4926533,5137639⟩,
  ⟨4925981,5137108⟩,
  ⟨4925430,5136577⟩,
  ⟨4924880,5136047⟩,
  ⟨4924330,5135518⟩,
  ⟨4923781,5134989⟩,
  ⟨4923233,5134461⟩,
  ⟨4922685,5133934⟩,
  ⟨4922138,5133407⟩,
  ⟨4921592,5132882⟩,
  ⟨4921047,5132356⟩,
  ⟨4920502,5131832⟩,
  ⟨4919958,5131308⟩,
  ⟨4919415,5130785⟩,
  ⟨4918872,5130262⟩,
  ⟨4918330,5129741⟩,
  ⟨4917789,5129219⟩,
  ⟨4917248,5128699⟩,
  ⟨4916708,5128179⟩,
  ⟨4916169,5127660⟩,
  ⟨4915631,5127142⟩,
  ⟨4915093,5126624⟩,
  ⟨4914556,5126107⟩,
  ⟨4914019,5125590⟩,
  ⟨4913484,5125074⟩,
  ⟨4912948,5124559⟩,
  ⟨4912414,5124045⟩,
  ⟨4911880,5123531⟩,
  ⟨4911347,5123018⟩
]

theorem screenB592400Block00704_00736 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00704 screenB592400Boundary00736 screenB592400Rows00704_00736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 704 screenB592400Rows00704_00736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows00736_00768 : List CellEndpoint := [
  ⟨4910815,5122505⟩,
  ⟨4910283,5121993⟩,
  ⟨4909752,5121482⟩,
  ⟨4909222,5120971⟩,
  ⟨4908692,5120461⟩,
  ⟨4908163,5119952⟩,
  ⟨4907634,5119443⟩,
  ⟨4907107,5118935⟩,
  ⟨4906580,5118428⟩,
  ⟨4906053,5117921⟩,
  ⟨4905527,5117415⟩,
  ⟨4905002,5116910⟩,
  ⟨4904478,5116405⟩,
  ⟨4903954,5115900⟩,
  ⟨4903431,5115397⟩,
  ⟨4902908,5114894⟩,
  ⟨4902386,5114391⟩,
  ⟨4901865,5113890⟩,
  ⟨4901344,5113388⟩,
  ⟨4900824,5112888⟩,
  ⟨4900305,5112388⟩,
  ⟨4899786,5111889⟩,
  ⟨4899268,5111390⟩,
  ⟨4898751,5110892⟩,
  ⟨4898234,5110395⟩,
  ⟨4897717,5109898⟩,
  ⟨4897202,5109401⟩,
  ⟨4896687,5108906⟩,
  ⟨4896173,5108411⟩,
  ⟨4895659,5107916⟩,
  ⟨4895146,5107423⟩,
  ⟨4894633,5106929⟩
]

theorem screenB592400Block00736_00768 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00736 screenB592400Boundary00768 screenB592400Rows00736_00768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 736 screenB592400Rows00736_00768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows00768_00800 : List CellEndpoint := [
  ⟨4894121,5106437⟩,
  ⟨4893610,5105945⟩,
  ⟨4893100,5105453⟩,
  ⟨4892590,5104962⟩,
  ⟨4892080,5104472⟩,
  ⟨4891571,5103983⟩,
  ⟨4891063,5103493⟩,
  ⟨4890556,5103005⟩,
  ⟨4890049,5102517⟩,
  ⟨4889542,5102030⟩,
  ⟨4889037,5101543⟩,
  ⟨4888531,5101057⟩,
  ⟨4888027,5100571⟩,
  ⟨4887523,5100086⟩,
  ⟨4887019,5099602⟩,
  ⟨4886517,5099118⟩,
  ⟨4886014,5098635⟩,
  ⟨4885513,5098152⟩,
  ⟨4885012,5097670⟩,
  ⟨4884511,5097189⟩,
  ⟨4884012,5096708⟩,
  ⟨4883512,5096227⟩,
  ⟨4883014,5095747⟩,
  ⟨4882516,5095268⟩,
  ⟨4882018,5094789⟩,
  ⟨4881521,5094311⟩,
  ⟨4881025,5093834⟩,
  ⟨4880529,5093357⟩,
  ⟨4880034,5092880⟩,
  ⟨4879539,5092404⟩,
  ⟨4879045,5091929⟩,
  ⟨4878552,5091454⟩
]

theorem screenB592400Block00768_00800 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00768 screenB592400Boundary00800 screenB592400Rows00768_00800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 768 screenB592400Rows00768_00800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows00800_00832 : List CellEndpoint := [
  ⟨4878059,5090980⟩,
  ⟨4877567,5090506⟩,
  ⟨4877075,5090033⟩,
  ⟨4876584,5089560⟩,
  ⟨4876093,5089088⟩,
  ⟨4875603,5088617⟩,
  ⟨4875113,5088146⟩,
  ⟨4874624,5087675⟩,
  ⟨4874136,5087206⟩,
  ⟨4873648,5086736⟩,
  ⟨4873161,5086267⟩,
  ⟨4872674,5085799⟩,
  ⟨4872188,5085331⟩,
  ⟨4871702,5084864⟩,
  ⟨4871217,5084398⟩,
  ⟨4870733,5083931⟩,
  ⟨4870249,5083466⟩,
  ⟨4869766,5083001⟩,
  ⟨4869283,5082536⟩,
  ⟨4868800,5082072⟩,
  ⟨4868319,5081609⟩,
  ⟨4867837,5081146⟩,
  ⟨4867357,5080683⟩,
  ⟨4866877,5080222⟩,
  ⟨4866397,5079760⟩,
  ⟨4865918,5079299⟩,
  ⟨4865439,5078839⟩,
  ⟨4864961,5078379⟩,
  ⟨4864484,5077920⟩,
  ⟨4864007,5077461⟩,
  ⟨4863530,5077003⟩,
  ⟨4863055,5076545⟩
]

theorem screenB592400Block00800_00832 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00800 screenB592400Boundary00832 screenB592400Rows00800_00832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 800 screenB592400Rows00800_00832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows00832_00864 : List CellEndpoint := [
  ⟨4862579,5076088⟩,
  ⟨4862104,5075631⟩,
  ⟨4861630,5075175⟩,
  ⟨4861156,5074719⟩,
  ⟨4860683,5074264⟩,
  ⟨4860210,5073809⟩,
  ⟨4859738,5073355⟩,
  ⟨4859266,5072901⟩,
  ⟨4858795,5072448⟩,
  ⟨4858325,5071995⟩,
  ⟨4857854,5071543⟩,
  ⟨4857385,5071091⟩,
  ⟨4856916,5070640⟩,
  ⟨4856447,5070190⟩,
  ⟨4855979,5069739⟩,
  ⟨4855511,5069290⟩,
  ⟨4855044,5068840⟩,
  ⟨4854578,5068392⟩,
  ⟨4854112,5067944⟩,
  ⟨4853646,5067496⟩,
  ⟨4853181,5067049⟩,
  ⟨4852717,5066602⟩,
  ⟨4852253,5066155⟩,
  ⟨4851789,5065710⟩,
  ⟨4851326,5065264⟩,
  ⟨4850864,5064820⟩,
  ⟨4850401,5064375⟩,
  ⟨4849940,5063931⟩,
  ⟨4849479,5063488⟩,
  ⟨4849018,5063045⟩,
  ⟨4848558,5062603⟩,
  ⟨4848099,5062161⟩
]

theorem screenB592400Block00832_00864 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00832 screenB592400Boundary00864 screenB592400Rows00832_00864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 832 screenB592400Rows00832_00864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows00864_00896 : List CellEndpoint := [
  ⟨4847640,5061719⟩,
  ⟨4847181,5061278⟩,
  ⟨4846723,5060838⟩,
  ⟨4846265,5060398⟩,
  ⟨4845808,5059958⟩,
  ⟨4845352,5059519⟩,
  ⟨4844896,5059080⟩,
  ⟨4844440,5058642⟩,
  ⟨4843985,5058204⟩,
  ⟨4843530,5057767⟩,
  ⟨4843076,5057330⟩,
  ⟨4842622,5056894⟩,
  ⟨4842169,5056458⟩,
  ⟨4841716,5056023⟩,
  ⟨4841264,5055588⟩,
  ⟨4840812,5055154⟩,
  ⟨4840360,5054720⟩,
  ⟨4839910,5054286⟩,
  ⟨4839459,5053853⟩,
  ⟨4839009,5053420⟩,
  ⟨4838560,5052988⟩,
  ⟨4838111,5052556⟩,
  ⟨4837662,5052125⟩,
  ⟨4837214,5051694⟩,
  ⟨4836767,5051264⟩,
  ⟨4836319,5050834⟩,
  ⟨4835873,5050405⟩,
  ⟨4835427,5049976⟩,
  ⟨4834981,5049547⟩,
  ⟨4834535,5049119⟩,
  ⟨4834091,5048691⟩,
  ⟨4833646,5048264⟩
]

theorem screenB592400Block00864_00896 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00864 screenB592400Boundary00896 screenB592400Rows00864_00896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 864 screenB592400Rows00864_00896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows00896_00928 : List CellEndpoint := [
  ⟨4833202,5047837⟩,
  ⟨4832759,5047411⟩,
  ⟨4832316,5046985⟩,
  ⟨4831873,5046559⟩,
  ⟨4831431,5046134⟩,
  ⟨4830990,5045710⟩,
  ⟨4830548,5045286⟩,
  ⟨4830108,5044862⟩,
  ⟨4829667,5044439⟩,
  ⟨4829228,5044016⟩,
  ⟨4828788,5043593⟩,
  ⟨4828349,5043171⟩,
  ⟨4827911,5042750⟩,
  ⟨4827473,5042329⟩,
  ⟨4827035,5041908⟩,
  ⟨4826598,5041488⟩,
  ⟨4826161,5041068⟩,
  ⟨4825725,5040649⟩,
  ⟨4825289,5040230⟩,
  ⟨4824854,5039811⟩,
  ⟨4824419,5039393⟩,
  ⟨4823984,5038975⟩,
  ⟨4823550,5038558⟩,
  ⟨4823116,5038141⟩,
  ⟨4822683,5037725⟩,
  ⟨4822250,5037309⟩,
  ⟨4821818,5036893⟩,
  ⟨4821386,5036478⟩,
  ⟨4820955,5036063⟩,
  ⟨4820524,5035649⟩,
  ⟨4820093,5035235⟩,
  ⟨4819663,5034821⟩
]

theorem screenB592400Block00896_00928 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00896 screenB592400Boundary00928 screenB592400Rows00896_00928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 896 screenB592400Rows00896_00928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows00928_00960 : List CellEndpoint := [
  ⟨4819233,5034408⟩,
  ⟨4818804,5033996⟩,
  ⟨4818375,5033583⟩,
  ⟨4817946,5033172⟩,
  ⟨4817518,5032760⟩,
  ⟨4817091,5032349⟩,
  ⟨4816663,5031938⟩,
  ⟨4816237,5031528⟩,
  ⟨4815810,5031118⟩,
  ⟨4815384,5030709⟩,
  ⟨4814959,5030300⟩,
  ⟨4814534,5029891⟩,
  ⟨4814109,5029483⟩,
  ⟨4813685,5029075⟩,
  ⟨4813261,5028668⟩,
  ⟨4812837,5028261⟩,
  ⟨4812414,5027855⟩,
  ⟨4811992,5027448⟩,
  ⟨4811569,5027043⟩,
  ⟨4811148,5026637⟩,
  ⟨4810726,5026232⟩,
  ⟨4810305,5025828⟩,
  ⟨4809885,5025423⟩,
  ⟨4809464,5025020⟩,
  ⟨4809045,5024616⟩,
  ⟨4808625,5024213⟩,
  ⟨4808206,5023811⟩,
  ⟨4807788,5023408⟩,
  ⟨4807370,5023006⟩,
  ⟨4806952,5022605⟩,
  ⟨4806535,5022204⟩,
  ⟨4806118,5021803⟩
]

theorem screenB592400Block00928_00960 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00928 screenB592400Boundary00960 screenB592400Rows00928_00960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 928 screenB592400Rows00928_00960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows00960_00992 : List CellEndpoint := [
  ⟨4805701,5021403⟩,
  ⟨4805285,5021003⟩,
  ⟨4804869,5020604⟩,
  ⟨4804454,5020205⟩,
  ⟨4804039,5019806⟩,
  ⟨4803624,5019407⟩,
  ⟨4803210,5019009⟩,
  ⟨4802797,5018612⟩,
  ⟨4802383,5018215⟩,
  ⟨4801970,5017818⟩,
  ⟨4801558,5017421⟩,
  ⟨4801146,5017025⟩,
  ⟨4800734,5016630⟩,
  ⟨4800322,5016234⟩,
  ⟨4799911,5015839⟩,
  ⟨4799501,5015445⟩,
  ⟨4799090,5015051⟩,
  ⟨4798681,5014657⟩,
  ⟨4798271,5014263⟩,
  ⟨4797862,5013870⟩,
  ⟨4797453,5013478⟩,
  ⟨4797045,5013085⟩,
  ⟨4796637,5012693⟩,
  ⟨4796230,5012302⟩,
  ⟨4795822,5011911⟩,
  ⟨4795416,5011520⟩,
  ⟨4795009,5011129⟩,
  ⟨4794603,5010739⟩,
  ⟨4794198,5010350⟩,
  ⟨4793792,5009960⟩,
  ⟨4793387,5009571⟩,
  ⟨4792983,5009183⟩
]

theorem screenB592400Block00960_00992 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00960 screenB592400Boundary00992 screenB592400Rows00960_00992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 960 screenB592400Rows00960_00992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows00992_01024 : List CellEndpoint := [
  ⟨4792579,5008794⟩,
  ⟨4792175,5008406⟩,
  ⟨4791772,5008019⟩,
  ⟨4791369,5007632⟩,
  ⟨4790966,5007245⟩,
  ⟨4790564,5006858⟩,
  ⟨4790162,5006472⟩,
  ⟨4789760,5006086⟩,
  ⟨4789359,5005701⟩,
  ⟨4788958,5005316⟩,
  ⟨4788558,5004931⟩,
  ⟨4788158,5004547⟩,
  ⟨4787758,5004163⟩,
  ⟨4787359,5003780⟩,
  ⟨4786960,5003396⟩,
  ⟨4786562,5003013⟩,
  ⟨4786163,5002631⟩,
  ⟨4785765,5002249⟩,
  ⟨4785368,5001867⟩,
  ⟨4784971,5001485⟩,
  ⟨4784574,5001104⟩,
  ⟨4784178,5000723⟩,
  ⟨4783782,5000343⟩,
  ⟨4783386,4999963⟩,
  ⟨4782991,4999583⟩,
  ⟨4782596,4999204⟩,
  ⟨4782201,4998825⟩,
  ⟨4781807,4998446⟩,
  ⟨4781413,4998068⟩,
  ⟨4781019,4997690⟩,
  ⟨4780626,4997312⟩,
  ⟨4780233,4996935⟩
]

theorem screenB592400Block00992_01024 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00992 screenB592400Boundary01024 screenB592400Rows00992_01024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 992 screenB592400Rows00992_01024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows00000_00064 : List CellEndpoint := screenB592400Rows00000_00032++screenB592400Rows00032_00064
theorem screenB592400Block00000_00064 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00000 screenB592400Boundary00064 screenB592400Rows00000_00064 :=
  screenB592400Block00000_00032.append screenB592400Block00032_00064

def screenB592400Rows00064_00128 : List CellEndpoint := screenB592400Rows00064_00096++screenB592400Rows00096_00128
theorem screenB592400Block00064_00128 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00064 screenB592400Boundary00128 screenB592400Rows00064_00128 :=
  screenB592400Block00064_00096.append screenB592400Block00096_00128

def screenB592400Rows00000_00128 : List CellEndpoint := screenB592400Rows00000_00064++screenB592400Rows00064_00128
theorem screenB592400Block00000_00128 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00000 screenB592400Boundary00128 screenB592400Rows00000_00128 :=
  screenB592400Block00000_00064.append screenB592400Block00064_00128

def screenB592400Rows00128_00192 : List CellEndpoint := screenB592400Rows00128_00160++screenB592400Rows00160_00192
theorem screenB592400Block00128_00192 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00128 screenB592400Boundary00192 screenB592400Rows00128_00192 :=
  screenB592400Block00128_00160.append screenB592400Block00160_00192

def screenB592400Rows00192_00256 : List CellEndpoint := screenB592400Rows00192_00224++screenB592400Rows00224_00256
theorem screenB592400Block00192_00256 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00192 screenB592400Boundary00256 screenB592400Rows00192_00256 :=
  screenB592400Block00192_00224.append screenB592400Block00224_00256

def screenB592400Rows00128_00256 : List CellEndpoint := screenB592400Rows00128_00192++screenB592400Rows00192_00256
theorem screenB592400Block00128_00256 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00128 screenB592400Boundary00256 screenB592400Rows00128_00256 :=
  screenB592400Block00128_00192.append screenB592400Block00192_00256

def screenB592400Rows00000_00256 : List CellEndpoint := screenB592400Rows00000_00128++screenB592400Rows00128_00256
theorem screenB592400Block00000_00256 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00000 screenB592400Boundary00256 screenB592400Rows00000_00256 :=
  screenB592400Block00000_00128.append screenB592400Block00128_00256

def screenB592400Rows00256_00320 : List CellEndpoint := screenB592400Rows00256_00288++screenB592400Rows00288_00320
theorem screenB592400Block00256_00320 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00256 screenB592400Boundary00320 screenB592400Rows00256_00320 :=
  screenB592400Block00256_00288.append screenB592400Block00288_00320

def screenB592400Rows00320_00384 : List CellEndpoint := screenB592400Rows00320_00352++screenB592400Rows00352_00384
theorem screenB592400Block00320_00384 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00320 screenB592400Boundary00384 screenB592400Rows00320_00384 :=
  screenB592400Block00320_00352.append screenB592400Block00352_00384

def screenB592400Rows00256_00384 : List CellEndpoint := screenB592400Rows00256_00320++screenB592400Rows00320_00384
theorem screenB592400Block00256_00384 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00256 screenB592400Boundary00384 screenB592400Rows00256_00384 :=
  screenB592400Block00256_00320.append screenB592400Block00320_00384

def screenB592400Rows00384_00448 : List CellEndpoint := screenB592400Rows00384_00416++screenB592400Rows00416_00448
theorem screenB592400Block00384_00448 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00384 screenB592400Boundary00448 screenB592400Rows00384_00448 :=
  screenB592400Block00384_00416.append screenB592400Block00416_00448

def screenB592400Rows00448_00512 : List CellEndpoint := screenB592400Rows00448_00480++screenB592400Rows00480_00512
theorem screenB592400Block00448_00512 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00448 screenB592400Boundary00512 screenB592400Rows00448_00512 :=
  screenB592400Block00448_00480.append screenB592400Block00480_00512

def screenB592400Rows00384_00512 : List CellEndpoint := screenB592400Rows00384_00448++screenB592400Rows00448_00512
theorem screenB592400Block00384_00512 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00384 screenB592400Boundary00512 screenB592400Rows00384_00512 :=
  screenB592400Block00384_00448.append screenB592400Block00448_00512

def screenB592400Rows00256_00512 : List CellEndpoint := screenB592400Rows00256_00384++screenB592400Rows00384_00512
theorem screenB592400Block00256_00512 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00256 screenB592400Boundary00512 screenB592400Rows00256_00512 :=
  screenB592400Block00256_00384.append screenB592400Block00384_00512

def screenB592400Rows00000_00512 : List CellEndpoint := screenB592400Rows00000_00256++screenB592400Rows00256_00512
theorem screenB592400Block00000_00512 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00000 screenB592400Boundary00512 screenB592400Rows00000_00512 :=
  screenB592400Block00000_00256.append screenB592400Block00256_00512

def screenB592400Rows00512_00576 : List CellEndpoint := screenB592400Rows00512_00544++screenB592400Rows00544_00576
theorem screenB592400Block00512_00576 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00512 screenB592400Boundary00576 screenB592400Rows00512_00576 :=
  screenB592400Block00512_00544.append screenB592400Block00544_00576

def screenB592400Rows00576_00640 : List CellEndpoint := screenB592400Rows00576_00608++screenB592400Rows00608_00640
theorem screenB592400Block00576_00640 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00576 screenB592400Boundary00640 screenB592400Rows00576_00640 :=
  screenB592400Block00576_00608.append screenB592400Block00608_00640

def screenB592400Rows00512_00640 : List CellEndpoint := screenB592400Rows00512_00576++screenB592400Rows00576_00640
theorem screenB592400Block00512_00640 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00512 screenB592400Boundary00640 screenB592400Rows00512_00640 :=
  screenB592400Block00512_00576.append screenB592400Block00576_00640

def screenB592400Rows00640_00704 : List CellEndpoint := screenB592400Rows00640_00672++screenB592400Rows00672_00704
theorem screenB592400Block00640_00704 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00640 screenB592400Boundary00704 screenB592400Rows00640_00704 :=
  screenB592400Block00640_00672.append screenB592400Block00672_00704

def screenB592400Rows00704_00768 : List CellEndpoint := screenB592400Rows00704_00736++screenB592400Rows00736_00768
theorem screenB592400Block00704_00768 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00704 screenB592400Boundary00768 screenB592400Rows00704_00768 :=
  screenB592400Block00704_00736.append screenB592400Block00736_00768

def screenB592400Rows00640_00768 : List CellEndpoint := screenB592400Rows00640_00704++screenB592400Rows00704_00768
theorem screenB592400Block00640_00768 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00640 screenB592400Boundary00768 screenB592400Rows00640_00768 :=
  screenB592400Block00640_00704.append screenB592400Block00704_00768

def screenB592400Rows00512_00768 : List CellEndpoint := screenB592400Rows00512_00640++screenB592400Rows00640_00768
theorem screenB592400Block00512_00768 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00512 screenB592400Boundary00768 screenB592400Rows00512_00768 :=
  screenB592400Block00512_00640.append screenB592400Block00640_00768

def screenB592400Rows00768_00832 : List CellEndpoint := screenB592400Rows00768_00800++screenB592400Rows00800_00832
theorem screenB592400Block00768_00832 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00768 screenB592400Boundary00832 screenB592400Rows00768_00832 :=
  screenB592400Block00768_00800.append screenB592400Block00800_00832

def screenB592400Rows00832_00896 : List CellEndpoint := screenB592400Rows00832_00864++screenB592400Rows00864_00896
theorem screenB592400Block00832_00896 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00832 screenB592400Boundary00896 screenB592400Rows00832_00896 :=
  screenB592400Block00832_00864.append screenB592400Block00864_00896

def screenB592400Rows00768_00896 : List CellEndpoint := screenB592400Rows00768_00832++screenB592400Rows00832_00896
theorem screenB592400Block00768_00896 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00768 screenB592400Boundary00896 screenB592400Rows00768_00896 :=
  screenB592400Block00768_00832.append screenB592400Block00832_00896

def screenB592400Rows00896_00960 : List CellEndpoint := screenB592400Rows00896_00928++screenB592400Rows00928_00960
theorem screenB592400Block00896_00960 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00896 screenB592400Boundary00960 screenB592400Rows00896_00960 :=
  screenB592400Block00896_00928.append screenB592400Block00928_00960

def screenB592400Rows00960_01024 : List CellEndpoint := screenB592400Rows00960_00992++screenB592400Rows00992_01024
theorem screenB592400Block00960_01024 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00960 screenB592400Boundary01024 screenB592400Rows00960_01024 :=
  screenB592400Block00960_00992.append screenB592400Block00992_01024

def screenB592400Rows00896_01024 : List CellEndpoint := screenB592400Rows00896_00960++screenB592400Rows00960_01024
theorem screenB592400Block00896_01024 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00896 screenB592400Boundary01024 screenB592400Rows00896_01024 :=
  screenB592400Block00896_00960.append screenB592400Block00960_01024

def screenB592400Rows00768_01024 : List CellEndpoint := screenB592400Rows00768_00896++screenB592400Rows00896_01024
theorem screenB592400Block00768_01024 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00768 screenB592400Boundary01024 screenB592400Rows00768_01024 :=
  screenB592400Block00768_00896.append screenB592400Block00896_01024

def screenB592400Rows00512_01024 : List CellEndpoint := screenB592400Rows00512_00768++screenB592400Rows00768_01024
theorem screenB592400Block00512_01024 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00512 screenB592400Boundary01024 screenB592400Rows00512_01024 :=
  screenB592400Block00512_00768.append screenB592400Block00768_01024

def screenB592400Rows00000_01024 : List CellEndpoint := screenB592400Rows00000_00512++screenB592400Rows00512_01024
theorem screenB592400Block00000_01024 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00000 screenB592400Boundary01024 screenB592400Rows00000_01024 :=
  screenB592400Block00000_00512.append screenB592400Block00512_01024

end V8.RealModel.ScreenGrid
