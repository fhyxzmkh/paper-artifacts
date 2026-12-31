import V8Math.ScreenB558500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB558500Rows00000_00032 : List CellEndpoint := [
  ⟨7051333,8000000⟩,
  ⟨6855860,7202614⟩,
  ⟨6738990,7011204⟩,
  ⟨6654876,6896866⟩,
  ⟨6588922,6814624⟩,
  ⟨6534561,6750169⟩,
  ⟨6488259,6697064⟩,
  ⟨6447893,6651846⟩,
  ⟨6412086,6612438⟩,
  ⟨6379893,6577489⟩,
  ⟨6350636,6546075⟩,
  ⟨6323814,6517532⟩,
  ⟨6299043,6491370⟩,
  ⟨6276026,6467213⟩,
  ⟨6254525,6444770⟩,
  ⟨6234348,6423809⟩,
  ⟨6215338,6404142⟩,
  ⟨6197364,6385615⟩,
  ⟨6180316,6368100⟩,
  ⟨6164101,6351490⟩,
  ⟨6148639,6335693⟩,
  ⟨6133863,6320632⟩,
  ⟨6119711,6306241⟩,
  ⟨6106133,6292459⟩,
  ⟨6093082,6279237⟩,
  ⟨6080518,6266530⟩,
  ⟨6068404,6254298⟩,
  ⟨6056710,6242506⟩,
  ⟨6045405,6231123⟩,
  ⟨6034465,6220121⟩,
  ⟨6023865,6209474⟩,
  ⟨6013585,6199160⟩
]

theorem screenB558500Block00000_00032 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00000 screenB558500Boundary00032 screenB558500Rows00000_00032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 0 screenB558500Rows00000_00032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows00032_00064 : List CellEndpoint := [
  ⟨6003605,6189157⟩,
  ⟨5993908,6179448⟩,
  ⟨5984478,6170014⟩,
  ⟨5975300,6160841⟩,
  ⟨5966361,6151914⟩,
  ⟨5957648,6143219⟩,
  ⟨5949150,6134745⟩,
  ⟨5940855,6126481⟩,
  ⟨5932755,6118415⟩,
  ⟨5924840,6110539⟩,
  ⟨5917101,6102843⟩,
  ⟨5909531,6095320⟩,
  ⟨5902123,6087961⟩,
  ⟨5894868,6080759⟩,
  ⟨5887762,6073707⟩,
  ⟨5880797,6066800⟩,
  ⟨5873968,6060031⟩,
  ⟨5867270,6053394⟩,
  ⟨5860697,6046885⟩,
  ⟨5854245,6040498⟩,
  ⟨5847910,6034229⟩,
  ⟨5841687,6028074⟩,
  ⟨5835571,6022027⟩,
  ⟨5829560,6016086⟩,
  ⟨5823650,6010247⟩,
  ⟨5817837,6004506⟩,
  ⟨5812118,5998859⟩,
  ⟨5806490,5993304⟩,
  ⟨5800949,5987838⟩,
  ⟨5795494,5982457⟩,
  ⟨5790122,5977159⟩,
  ⟨5784829,5971942⟩
]

theorem screenB558500Block00032_00064 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00032 screenB558500Boundary00064 screenB558500Rows00032_00064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 32 screenB558500Rows00032_00064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows00064_00096 : List CellEndpoint := [
  ⟨5779615,5966803⟩,
  ⟨5774475,5961739⟩,
  ⟨5769408,5956749⟩,
  ⟨5764413,5951830⟩,
  ⟨5759486,5946979⟩,
  ⟨5754626,5942196⟩,
  ⟨5749831,5937479⟩,
  ⟨5745100,5932824⟩,
  ⟨5740431,5928232⟩,
  ⟨5735821,5923699⟩,
  ⟨5731270,5919225⟩,
  ⟨5726775,5914807⟩,
  ⟨5722337,5910446⟩,
  ⟨5717952,5906138⟩,
  ⟨5713620,5901883⟩,
  ⟨5709339,5897679⟩,
  ⟨5705109,5893525⟩,
  ⟨5700928,5889420⟩,
  ⟨5696794,5885363⟩,
  ⟨5692707,5881352⟩,
  ⟨5688666,5877387⟩,
  ⟨5684670,5873467⟩,
  ⟨5680717,5869589⟩,
  ⟨5676806,5865755⟩,
  ⟨5672938,5861961⟩,
  ⟨5669110,5858209⟩,
  ⟨5665322,5854495⟩,
  ⟨5661573,5850821⟩,
  ⟨5657862,5847185⟩,
  ⟨5654189,5843586⟩,
  ⟨5650552,5840023⟩,
  ⟨5646951,5836496⟩
]

theorem screenB558500Block00064_00096 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00064 screenB558500Boundary00096 screenB558500Rows00064_00096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 64 screenB558500Rows00064_00096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows00096_00128 : List CellEndpoint := [
  ⟨5643385,5833004⟩,
  ⟨5639854,5829547⟩,
  ⟨5636357,5826122⟩,
  ⟨5632893,5822731⟩,
  ⟨5629461,5819372⟩,
  ⟨5626061,5816044⟩,
  ⟨5622692,5812748⟩,
  ⟨5619355,5809482⟩,
  ⟨5616047,5806246⟩,
  ⟨5612768,5803039⟩,
  ⟨5609519,5799860⟩,
  ⟨5606298,5796710⟩,
  ⟨5603105,5793588⟩,
  ⟨5599940,5790493⟩,
  ⟨5596801,5787425⟩,
  ⟨5593690,5784383⟩,
  ⟨5590604,5781366⟩,
  ⟨5587543,5778375⟩,
  ⟨5584508,5775409⟩,
  ⟨5581498,5772468⟩,
  ⟨5578512,5769550⟩,
  ⟨5575550,5766656⟩,
  ⟨5572611,5763786⟩,
  ⟨5569696,5760938⟩,
  ⟨5566803,5758113⟩,
  ⟨5563933,5755310⟩,
  ⟨5561084,5752528⟩,
  ⟨5558258,5749768⟩,
  ⟨5555453,5747030⟩,
  ⟨5552669,5744312⟩,
  ⟨5549905,5741614⟩,
  ⟨5547162,5738937⟩
]

theorem screenB558500Block00096_00128 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00096 screenB558500Boundary00128 screenB558500Rows00096_00128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 96 screenB558500Rows00096_00128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows00128_00160 : List CellEndpoint := [
  ⟨5544439,5736279⟩,
  ⟨5541736,5733641⟩,
  ⟨5539052,5731023⟩,
  ⟨5536388,5728423⟩,
  ⟨5533742,5725842⟩,
  ⟨5531115,5723279⟩,
  ⟨5528507,5720734⟩,
  ⟨5525916,5718208⟩,
  ⟨5523344,5715698⟩,
  ⟨5520788,5713207⟩,
  ⟨5518251,5710732⟩,
  ⟨5515730,5708274⟩,
  ⟨5513226,5705833⟩,
  ⟨5510739,5703408⟩,
  ⟨5508269,5700999⟩,
  ⟨5505814,5698607⟩,
  ⟨5503376,5696230⟩,
  ⟨5500953,5693868⟩,
  ⟨5498546,5691522⟩,
  ⟨5496154,5689191⟩,
  ⟨5493777,5686875⟩,
  ⟨5491415,5684574⟩,
  ⟨5489068,5682287⟩,
  ⟨5486735,5680014⟩,
  ⟨5484417,5677756⟩,
  ⟨5482113,5675511⟩,
  ⟨5479823,5673281⟩,
  ⟨5477547,5671064⟩,
  ⟨5475285,5668860⟩,
  ⟨5473036,5666670⟩,
  ⟨5470800,5664492⟩,
  ⟨5468577,5662328⟩
]

theorem screenB558500Block00128_00160 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00128 screenB558500Boundary00160 screenB558500Rows00128_00160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 128 screenB558500Rows00128_00160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows00160_00192 : List CellEndpoint := [
  ⟨5466368,5660177⟩,
  ⟨5464171,5658038⟩,
  ⟨5461987,5655912⟩,
  ⟨5459816,5653798⟩,
  ⟨5457657,5651696⟩,
  ⟨5455510,5649606⟩,
  ⟨5453376,5647528⟩,
  ⟨5451253,5645462⟩,
  ⟨5449142,5643408⟩,
  ⟨5447043,5641365⟩,
  ⟨5444955,5639333⟩,
  ⟨5442879,5637313⟩,
  ⟨5440814,5635303⟩,
  ⟨5438760,5633305⟩,
  ⟨5436718,5631318⟩,
  ⟨5434686,5629341⟩,
  ⟨5432665,5627375⟩,
  ⟨5430655,5625419⟩,
  ⟨5428655,5623474⟩,
  ⟨5426666,5621539⟩,
  ⟨5424687,5619614⟩,
  ⟨5422718,5617700⟩,
  ⟨5420759,5615795⟩,
  ⟨5418811,5613900⟩,
  ⟨5416872,5612015⟩,
  ⟨5414943,5610139⟩,
  ⟨5413024,5608273⟩,
  ⟨5411115,5606416⟩,
  ⟨5409215,5604569⟩,
  ⟨5407324,5602731⟩,
  ⟨5405443,5600902⟩,
  ⟨5403570,5599082⟩
]

theorem screenB558500Block00160_00192 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00160 screenB558500Boundary00192 screenB558500Rows00160_00192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 160 screenB558500Rows00160_00192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows00192_00224 : List CellEndpoint := [
  ⟨5401707,5597271⟩,
  ⟨5399853,5595468⟩,
  ⟨5398008,5593675⟩,
  ⟨5396172,5591890⟩,
  ⟨5394345,5590114⟩,
  ⟨5392526,5588347⟩,
  ⟨5390716,5586588⟩,
  ⟨5388914,5584837⟩,
  ⟨5387121,5583094⟩,
  ⟨5385336,5581360⟩,
  ⟨5383559,5579633⟩,
  ⟨5381791,5577915⟩,
  ⟨5380031,5576205⟩,
  ⟨5378278,5574502⟩,
  ⟨5376534,5572808⟩,
  ⟨5374797,5571121⟩,
  ⟨5373069,5569442⟩,
  ⟨5371348,5567770⟩,
  ⟨5369635,5566106⟩,
  ⟨5367929,5564449⟩,
  ⟨5366231,5562800⟩,
  ⟨5364540,5561158⟩,
  ⟨5362857,5559523⟩,
  ⟨5361181,5557895⟩,
  ⟨5359512,5556275⟩,
  ⟨5357850,5554661⟩,
  ⟨5356196,5553055⟩,
  ⟨5354548,5551455⟩,
  ⟨5352908,5549862⟩,
  ⟨5351274,5548276⟩,
  ⟨5349648,5546697⟩,
  ⟨5348028,5545124⟩
]

theorem screenB558500Block00192_00224 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00192 screenB558500Boundary00224 screenB558500Rows00192_00224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 192 screenB558500Rows00192_00224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows00224_00256 : List CellEndpoint := [
  ⟨5346415,5543558⟩,
  ⟨5344809,5541999⟩,
  ⟨5343209,5540446⟩,
  ⟨5341616,5538900⟩,
  ⟨5340029,5537360⟩,
  ⟨5338449,5535826⟩,
  ⟨5336876,5534299⟩,
  ⟨5335308,5532778⟩,
  ⟨5333747,5531263⟩,
  ⟨5332193,5529754⟩,
  ⟨5330644,5528251⟩,
  ⟨5329102,5526754⟩,
  ⟨5327565,5525263⟩,
  ⟨5326035,5523778⟩,
  ⟨5324511,5522299⟩,
  ⟨5322993,5520826⟩,
  ⟨5321480,5519359⟩,
  ⟨5319974,5517897⟩,
  ⟨5318473,5516441⟩,
  ⟨5316978,5514991⟩,
  ⟨5315489,5513546⟩,
  ⟨5314006,5512107⟩,
  ⟨5312528,5510674⟩,
  ⟨5311055,5509245⟩,
  ⟨5309589,5507823⟩,
  ⟨5308127,5506405⟩,
  ⟨5306672,5504993⟩,
  ⟨5305221,5503586⟩,
  ⟨5303776,5502185⟩,
  ⟨5302337,5500789⟩,
  ⟨5300902,5499398⟩,
  ⟨5299473,5498012⟩
]

theorem screenB558500Block00224_00256 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00224 screenB558500Boundary00256 screenB558500Rows00224_00256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 224 screenB558500Rows00224_00256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows00256_00288 : List CellEndpoint := [
  ⟨5298049,5496631⟩,
  ⟨5296630,5495255⟩,
  ⟨5295217,5493884⟩,
  ⟨5293808,5492518⟩,
  ⟨5292405,5491158⟩,
  ⟨5291006,5489802⟩,
  ⟨5289613,5488451⟩,
  ⟨5288224,5487104⟩,
  ⟨5286841,5485763⟩,
  ⟨5285462,5484426⟩,
  ⟨5284088,5483094⟩,
  ⟨5282719,5481767⟩,
  ⟨5281355,5480444⟩,
  ⟨5279995,5479126⟩,
  ⟨5278640,5477813⟩,
  ⟨5277290,5476504⟩,
  ⟨5275945,5475200⟩,
  ⟨5274604,5473900⟩,
  ⟨5273267,5472605⟩,
  ⟨5271935,5471314⟩,
  ⟨5270608,5470028⟩,
  ⟨5269285,5468745⟩,
  ⟨5267967,5467468⟩,
  ⟨5266652,5466194⟩,
  ⟨5265343,5464925⟩,
  ⟨5264037,5463660⟩,
  ⟨5262736,5462399⟩,
  ⟨5261440,5461143⟩,
  ⟨5260147,5459890⟩,
  ⟨5258859,5458642⟩,
  ⟨5257575,5457398⟩,
  ⟨5256295,5456158⟩
]

theorem screenB558500Block00256_00288 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00256 screenB558500Boundary00288 screenB558500Rows00256_00288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 256 screenB558500Rows00256_00288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows00288_00320 : List CellEndpoint := [
  ⟨5255019,5454922⟩,
  ⟨5253748,5453690⟩,
  ⟨5252480,5452462⟩,
  ⟨5251217,5451238⟩,
  ⟨5249957,5450018⟩,
  ⟨5248702,5448802⟩,
  ⟨5247451,5447589⟩,
  ⟨5246203,5446381⟩,
  ⟨5244960,5445176⟩,
  ⟨5243720,5443976⟩,
  ⟨5242484,5442779⟩,
  ⟨5241252,5441585⟩,
  ⟨5240024,5440396⟩,
  ⟨5238800,5439210⟩,
  ⟨5237580,5438028⟩,
  ⟨5236363,5436850⟩,
  ⟨5235150,5435675⟩,
  ⟨5233941,5434504⟩,
  ⟨5232735,5433336⟩,
  ⟨5231533,5432172⟩,
  ⟨5230335,5431012⟩,
  ⟨5229140,5429855⟩,
  ⟨5227949,5428702⟩,
  ⟨5226761,5427552⟩,
  ⟨5225578,5426405⟩,
  ⟨5224397,5425262⟩,
  ⟨5223220,5424123⟩,
  ⟨5222047,5422986⟩,
  ⟨5220877,5421854⟩,
  ⟨5219710,5420724⟩,
  ⟨5218547,5419598⟩,
  ⟨5217387,5418475⟩
]

theorem screenB558500Block00288_00320 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00288 screenB558500Boundary00320 screenB558500Rows00288_00320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 288 screenB558500Rows00288_00320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows00320_00352 : List CellEndpoint := [
  ⟨5216231,5417356⟩,
  ⟨5215078,5416240⟩,
  ⟨5213928,5415127⟩,
  ⟨5212782,5414017⟩,
  ⟨5211639,5412910⟩,
  ⟨5210499,5411807⟩,
  ⟨5209363,5410707⟩,
  ⟨5208229,5409610⟩,
  ⟨5207099,5408516⟩,
  ⟨5205972,5407426⟩,
  ⟨5204849,5406338⟩,
  ⟨5203728,5405253⟩,
  ⟨5202611,5404172⟩,
  ⟨5201497,5403094⟩,
  ⟨5200385,5402018⟩,
  ⟨5199277,5400946⟩,
  ⟨5198172,5399877⟩,
  ⟨5197071,5398810⟩,
  ⟨5195972,5397747⟩,
  ⟨5194876,5396686⟩,
  ⟨5193783,5395629⟩,
  ⟨5192693,5394574⟩,
  ⟨5191606,5393522⟩,
  ⟨5190522,5392474⟩,
  ⟨5189441,5391428⟩,
  ⟨5188363,5390384⟩,
  ⟨5187288,5389344⟩,
  ⟨5186216,5388307⟩,
  ⟨5185146,5387272⟩,
  ⟨5184080,5386240⟩,
  ⟨5183016,5385211⟩,
  ⟨5181955,5384184⟩
]

theorem screenB558500Block00320_00352 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00320 screenB558500Boundary00352 screenB558500Rows00320_00352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 320 screenB558500Rows00320_00352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows00352_00384 : List CellEndpoint := [
  ⟨5180897,5383161⟩,
  ⟨5179842,5382140⟩,
  ⟨5178789,5381122⟩,
  ⟨5177739,5380106⟩,
  ⟨5176692,5379093⟩,
  ⟨5175648,5378083⟩,
  ⟨5174606,5377075⟩,
  ⟨5173567,5376070⟩,
  ⟨5172531,5375068⟩,
  ⟨5171498,5374068⟩,
  ⟨5170467,5373071⟩,
  ⟨5169439,5372077⟩,
  ⟨5168413,5371085⟩,
  ⟨5167390,5370095⟩,
  ⟨5166370,5369109⟩,
  ⟨5165352,5368124⟩,
  ⟨5164337,5367142⟩,
  ⟨5163324,5366163⟩,
  ⟨5162314,5365186⟩,
  ⟨5161306,5364212⟩,
  ⟨5160301,5363240⟩,
  ⟨5159299,5362270⟩,
  ⟨5158299,5361303⟩,
  ⟨5157301,5360339⟩,
  ⟨5156306,5359376⟩,
  ⟨5155314,5358417⟩,
  ⟨5154323,5357459⟩,
  ⟨5153336,5356504⟩,
  ⟨5152350,5355551⟩,
  ⟨5151367,5354601⟩,
  ⟨5150387,5353653⟩,
  ⟨5149409,5352707⟩
]

theorem screenB558500Block00352_00384 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00352 screenB558500Boundary00384 screenB558500Rows00352_00384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 352 screenB558500Rows00352_00384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows00384_00416 : List CellEndpoint := [
  ⟨5148433,5351764⟩,
  ⟨5147459,5350823⟩,
  ⟨5146488,5349884⟩,
  ⟨5145520,5348947⟩,
  ⟨5144553,5348013⟩,
  ⟨5143589,5347081⟩,
  ⟨5142627,5346151⟩,
  ⟨5141668,5345223⟩,
  ⟨5140711,5344298⟩,
  ⟨5139756,5343375⟩,
  ⟨5138803,5342454⟩,
  ⟨5137852,5341535⟩,
  ⟨5136904,5340619⟩,
  ⟨5135958,5339704⟩,
  ⟨5135014,5338792⟩,
  ⟨5134073,5337882⟩,
  ⟨5133133,5336974⟩,
  ⟨5132196,5336068⟩,
  ⟨5131261,5335164⟩,
  ⟨5130328,5334262⟩,
  ⟨5129397,5333363⟩,
  ⟨5128469,5332465⟩,
  ⟨5127542,5331570⟩,
  ⟨5126618,5330677⟩,
  ⟨5125696,5329785⟩,
  ⟨5124775,5328896⟩,
  ⟨5123857,5328009⟩,
  ⟨5122941,5327124⟩,
  ⟨5122027,5326240⟩,
  ⟨5121116,5325359⟩,
  ⟨5120206,5324480⟩,
  ⟨5119298,5323603⟩
]

theorem screenB558500Block00384_00416 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00384 screenB558500Boundary00416 screenB558500Rows00384_00416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 384 screenB558500Rows00384_00416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows00416_00448 : List CellEndpoint := [
  ⟨5118392,5322727⟩,
  ⟨5117488,5321854⟩,
  ⟨5116587,5320983⟩,
  ⟨5115687,5320114⟩,
  ⟨5114789,5319246⟩,
  ⟨5113894,5318381⟩,
  ⟨5113000,5317517⟩,
  ⟨5112108,5316655⟩,
  ⟨5111218,5315796⟩,
  ⟨5110330,5314938⟩,
  ⟨5109444,5314082⟩,
  ⟨5108560,5313228⟩,
  ⟨5107678,5312375⟩,
  ⟨5106798,5311525⟩,
  ⟨5105920,5310677⟩,
  ⟨5105043,5309830⟩,
  ⟨5104169,5308985⟩,
  ⟨5103296,5308142⟩,
  ⟨5102425,5307301⟩,
  ⟨5101556,5306462⟩,
  ⟨5100689,5305624⟩,
  ⟨5099824,5304788⟩,
  ⟨5098961,5303954⟩,
  ⟨5098099,5303122⟩,
  ⟨5097239,5302292⟩,
  ⟨5096381,5301463⟩,
  ⟨5095525,5300636⟩,
  ⟨5094671,5299811⟩,
  ⟨5093818,5298987⟩,
  ⟨5092968,5298166⟩,
  ⟨5092119,5297346⟩,
  ⟨5091271,5296527⟩
]

theorem screenB558500Block00416_00448 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00416 screenB558500Boundary00448 screenB558500Rows00416_00448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 416 screenB558500Rows00416_00448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows00448_00480 : List CellEndpoint := [
  ⟨5090426,5295711⟩,
  ⟨5089582,5294896⟩,
  ⟨5088740,5294083⟩,
  ⟨5087900,5293271⟩,
  ⟨5087062,5292462⟩,
  ⟨5086225,5291654⟩,
  ⟨5085390,5290847⟩,
  ⟨5084556,5290042⟩,
  ⟨5083725,5289239⟩,
  ⟨5082895,5288438⟩,
  ⟨5082066,5287638⟩,
  ⟨5081240,5286840⟩,
  ⟨5080415,5286043⟩,
  ⟨5079592,5285248⟩,
  ⟨5078770,5284455⟩,
  ⟨5077950,5283663⟩,
  ⟨5077132,5282873⟩,
  ⟨5076315,5282084⟩,
  ⟨5075500,5281297⟩,
  ⟨5074686,5280512⟩,
  ⟨5073875,5279728⟩,
  ⟨5073064,5278946⟩,
  ⟨5072256,5278165⟩,
  ⟨5071449,5277386⟩,
  ⟨5070643,5276608⟩,
  ⟨5069839,5275832⟩,
  ⟨5069037,5275058⟩,
  ⟨5068236,5274285⟩,
  ⟨5067437,5273513⟩,
  ⟨5066640,5272743⟩,
  ⟨5065844,5271975⟩,
  ⟨5065049,5271208⟩
]

theorem screenB558500Block00448_00480 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00448 screenB558500Boundary00480 screenB558500Rows00448_00480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 448 screenB558500Rows00448_00480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows00480_00512 : List CellEndpoint := [
  ⟨5064256,5270442⟩,
  ⟨5063465,5269678⟩,
  ⟨5062675,5268916⟩,
  ⟨5061886,5268155⟩,
  ⟨5061099,5267395⟩,
  ⟨5060314,5266637⟩,
  ⟨5059530,5265880⟩,
  ⟨5058748,5265125⟩,
  ⟨5057967,5264371⟩,
  ⟨5057188,5263619⟩,
  ⟨5056410,5262868⟩,
  ⟨5055633,5262119⟩,
  ⟨5054858,5261371⟩,
  ⟨5054085,5260624⟩,
  ⟨5053313,5259879⟩,
  ⟨5052542,5259135⟩,
  ⟨5051773,5258393⟩,
  ⟨5051005,5257652⟩,
  ⟨5050239,5256912⟩,
  ⟨5049474,5256174⟩,
  ⟨5048710,5255437⟩,
  ⟨5047948,5254702⟩,
  ⟨5047188,5253968⟩,
  ⟨5046428,5253235⟩,
  ⟨5045671,5252504⟩,
  ⟨5044914,5251774⟩,
  ⟨5044159,5251045⟩,
  ⟨5043405,5250318⟩,
  ⟨5042653,5249592⟩,
  ⟨5041902,5248867⟩,
  ⟨5041153,5248144⟩,
  ⟨5040404,5247422⟩
]

theorem screenB558500Block00480_00512 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00480 screenB558500Boundary00512 screenB558500Rows00480_00512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 480 screenB558500Rows00480_00512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows00512_00544 : List CellEndpoint := [
  ⟨5039658,5246702⟩,
  ⟨5038912,5245982⟩,
  ⟨5038168,5245264⟩,
  ⟨5037425,5244547⟩,
  ⟨5036684,5243832⟩,
  ⟨5035943,5243118⟩,
  ⟨5035205,5242405⟩,
  ⟨5034467,5241694⟩,
  ⟨5033731,5240983⟩,
  ⟨5032996,5240274⟩,
  ⟨5032263,5239567⟩,
  ⟨5031530,5238860⟩,
  ⟨5030799,5238155⟩,
  ⟨5030070,5237451⟩,
  ⟨5029341,5236748⟩,
  ⟨5028614,5236047⟩,
  ⟨5027888,5235347⟩,
  ⟨5027164,5234648⟩,
  ⟨5026441,5233950⟩,
  ⟨5025719,5233253⟩,
  ⟨5024998,5232558⟩,
  ⟨5024278,5231864⟩,
  ⟨5023560,5231171⟩,
  ⟨5022843,5230480⟩,
  ⟨5022127,5229789⟩,
  ⟨5021413,5229100⟩,
  ⟨5020700,5228412⟩,
  ⟨5019987,5227725⟩,
  ⟨5019277,5227039⟩,
  ⟨5018567,5226355⟩,
  ⟨5017859,5225672⟩,
  ⟨5017151,5224989⟩
]

theorem screenB558500Block00512_00544 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00512 screenB558500Boundary00544 screenB558500Rows00512_00544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 512 screenB558500Rows00512_00544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows00544_00576 : List CellEndpoint := [
  ⟨5016445,5224309⟩,
  ⟨5015741,5223629⟩,
  ⟨5015037,5222950⟩,
  ⟨5014335,5222273⟩,
  ⟨5013633,5221596⟩,
  ⟨5012933,5220921⟩,
  ⟨5012235,5220247⟩,
  ⟨5011537,5219574⟩,
  ⟨5010840,5218903⟩,
  ⟨5010145,5218232⟩,
  ⟨5009451,5217563⟩,
  ⟨5008758,5216894⟩,
  ⟨5008066,5216227⟩,
  ⟨5007375,5215561⟩,
  ⟨5006686,5214896⟩,
  ⟨5005997,5214232⟩,
  ⟨5005310,5213569⟩,
  ⟨5004624,5212908⟩,
  ⟨5003939,5212247⟩,
  ⟨5003255,5211588⟩,
  ⟨5002572,5210929⟩,
  ⟨5001891,5210272⟩,
  ⟨5001210,5209616⟩,
  ⟨5000531,5208961⟩,
  ⟨4999853,5208307⟩,
  ⟨4999175,5207654⟩,
  ⟨4998499,5207002⟩,
  ⟨4997824,5206351⟩,
  ⟨4997151,5205702⟩,
  ⟨4996478,5205053⟩,
  ⟨4995806,5204405⟩,
  ⟨4995135,5203759⟩
]

theorem screenB558500Block00544_00576 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00544 screenB558500Boundary00576 screenB558500Rows00544_00576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 544 screenB558500Rows00544_00576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows00576_00608 : List CellEndpoint := [
  ⟨4994466,5203113⟩,
  ⟨4993797,5202469⟩,
  ⟨4993130,5201825⟩,
  ⟨4992464,5201183⟩,
  ⟨4991798,5200541⟩,
  ⟨4991134,5199901⟩,
  ⟨4990471,5199262⟩,
  ⟨4989809,5198623⟩,
  ⟨4989148,5197986⟩,
  ⟨4988488,5197350⟩,
  ⟨4987829,5196715⟩,
  ⟨4987171,5196080⟩,
  ⟨4986514,5195447⟩,
  ⟨4985858,5194815⟩,
  ⟨4985204,5194184⟩,
  ⟨4984550,5193554⟩,
  ⟨4983897,5192924⟩,
  ⟨4983245,5192296⟩,
  ⟨4982595,5191669⟩,
  ⟨4981945,5191043⟩,
  ⟨4981296,5190417⟩,
  ⟨4980649,5189793⟩,
  ⟨4980002,5189170⟩,
  ⟨4979356,5188547⟩,
  ⟨4978712,5187926⟩,
  ⟨4978068,5187305⟩,
  ⟨4977425,5186686⟩,
  ⟨4976784,5186067⟩,
  ⟨4976143,5185450⟩,
  ⟨4975503,5184833⟩,
  ⟨4974864,5184218⟩,
  ⟨4974226,5183603⟩
]

theorem screenB558500Block00576_00608 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00576 screenB558500Boundary00608 screenB558500Rows00576_00608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 576 screenB558500Rows00576_00608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows00608_00640 : List CellEndpoint := [
  ⟨4973590,5182989⟩,
  ⟨4972954,5182376⟩,
  ⟨4972319,5181764⟩,
  ⟨4971685,5181154⟩,
  ⟨4971052,5180544⟩,
  ⟨4970420,5179934⟩,
  ⟨4969789,5179326⟩,
  ⟨4969159,5178719⟩,
  ⟨4968530,5178113⟩,
  ⟨4967902,5177507⟩,
  ⟨4967274,5176903⟩,
  ⟨4966648,5176299⟩,
  ⟨4966023,5175697⟩,
  ⟨4965398,5175095⟩,
  ⟨4964775,5174494⟩,
  ⟨4964152,5173894⟩,
  ⟨4963530,5173295⟩,
  ⟨4962910,5172697⟩,
  ⟨4962290,5172100⟩,
  ⟨4961671,5171503⟩,
  ⟨4961053,5170908⟩,
  ⟨4960436,5170313⟩,
  ⟨4959820,5169719⟩,
  ⟨4959204,5169127⟩,
  ⟨4958590,5168535⟩,
  ⟨4957976,5167943⟩,
  ⟨4957364,5167353⟩,
  ⟨4956752,5166764⟩,
  ⟨4956141,5166175⟩,
  ⟨4955531,5165588⟩,
  ⟨4954922,5165001⟩,
  ⟨4954314,5164415⟩
]

theorem screenB558500Block00608_00640 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00608 screenB558500Boundary00640 screenB558500Rows00608_00640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 608 screenB558500Rows00608_00640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows00640_00672 : List CellEndpoint := [
  ⟨4953707,5163830⟩,
  ⟨4953101,5163246⟩,
  ⟨4952495,5162662⟩,
  ⟨4951891,5162080⟩,
  ⟨4951287,5161498⟩,
  ⟨4950684,5160917⟩,
  ⟨4950082,5160337⟩,
  ⟨4949481,5159758⟩,
  ⟨4948880,5159180⟩,
  ⟨4948281,5158602⟩,
  ⟨4947682,5158026⟩,
  ⟨4947085,5157450⟩,
  ⟨4946488,5156875⟩,
  ⟨4945892,5156301⟩,
  ⟨4945296,5155727⟩,
  ⟨4944702,5155155⟩,
  ⟨4944108,5154583⟩,
  ⟨4943516,5154012⟩,
  ⟨4942924,5153442⟩,
  ⟨4942333,5152872⟩,
  ⟨4941743,5152304⟩,
  ⟨4941153,5151736⟩,
  ⟨4940565,5151169⟩,
  ⟨4939977,5150603⟩,
  ⟨4939390,5150038⟩,
  ⟨4938804,5149473⟩,
  ⟨4938219,5148910⟩,
  ⟨4937634,5148347⟩,
  ⟨4937051,5147784⟩,
  ⟨4936468,5147223⟩,
  ⟨4935886,5146662⟩,
  ⟨4935304,5146103⟩
]

theorem screenB558500Block00640_00672 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00640 screenB558500Boundary00672 screenB558500Rows00640_00672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 640 screenB558500Rows00640_00672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows00672_00704 : List CellEndpoint := [
  ⟨4934724,5145544⟩,
  ⟨4934144,5144985⟩,
  ⟨4933566,5144428⟩,
  ⟨4932987,5143871⟩,
  ⟨4932410,5143315⟩,
  ⟨4931834,5142760⟩,
  ⟨4931258,5142206⟩,
  ⟨4930683,5141652⟩,
  ⟨4930109,5141099⟩,
  ⟨4929536,5140547⟩,
  ⟨4928963,5139995⟩,
  ⟨4928391,5139445⟩,
  ⟨4927820,5138895⟩,
  ⟨4927250,5138346⟩,
  ⟨4926681,5137797⟩,
  ⟨4926112,5137250⟩,
  ⟨4925544,5136703⟩,
  ⟨4924977,5136157⟩,
  ⟨4924410,5135611⟩,
  ⟨4923845,5135066⟩,
  ⟨4923280,5134522⟩,
  ⟨4922716,5133979⟩,
  ⟨4922152,5133437⟩,
  ⟨4921590,5132895⟩,
  ⟨4921028,5132354⟩,
  ⟨4920467,5131814⟩,
  ⟨4919906,5131274⟩,
  ⟨4919347,5130735⟩,
  ⟨4918788,5130197⟩,
  ⟨4918230,5129659⟩,
  ⟨4917672,5129123⟩,
  ⟨4917115,5128587⟩
]

theorem screenB558500Block00672_00704 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00672 screenB558500Boundary00704 screenB558500Rows00672_00704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 672 screenB558500Rows00672_00704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows00704_00736 : List CellEndpoint := [
  ⟨4916559,5128051⟩,
  ⟨4916004,5127517⟩,
  ⟨4915450,5126983⟩,
  ⟨4914896,5126450⟩,
  ⟨4914343,5125917⟩,
  ⟨4913790,5125385⟩,
  ⟨4913239,5124854⟩,
  ⟨4912688,5124324⟩,
  ⟨4912138,5123794⟩,
  ⟨4911588,5123265⟩,
  ⟨4911039,5122737⟩,
  ⟨4910491,5122209⟩,
  ⟨4909944,5121682⟩,
  ⟨4909397,5121156⟩,
  ⟨4908851,5120630⟩,
  ⟨4908306,5120105⟩,
  ⟨4907762,5119581⟩,
  ⟨4907218,5119058⟩,
  ⟨4906675,5118535⟩,
  ⟨4906132,5118013⟩,
  ⟨4905590,5117491⟩,
  ⟨4905049,5116970⟩,
  ⟨4904509,5116450⟩,
  ⟨4903969,5115930⟩,
  ⟨4903430,5115412⟩,
  ⟨4902892,5114893⟩,
  ⟨4902354,5114376⟩,
  ⟨4901817,5113859⟩,
  ⟨4901281,5113343⟩,
  ⟨4900745,5112827⟩,
  ⟨4900211,5112312⟩,
  ⟨4899676,5111798⟩
]

theorem screenB558500Block00704_00736 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00704 screenB558500Boundary00736 screenB558500Rows00704_00736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 704 screenB558500Rows00704_00736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows00736_00768 : List CellEndpoint := [
  ⟨4899143,5111284⟩,
  ⟨4898610,5110772⟩,
  ⟨4898078,5110259⟩,
  ⟨4897546,5109748⟩,
  ⟨4897015,5109237⟩,
  ⟨4896485,5108726⟩,
  ⟨4895955,5108216⟩,
  ⟨4895426,5107707⟩,
  ⟨4894898,5107199⟩,
  ⟨4894370,5106691⟩,
  ⟨4893843,5106184⟩,
  ⟨4893317,5105677⟩,
  ⟨4892791,5105171⟩,
  ⟨4892266,5104666⟩,
  ⟨4891742,5104161⟩,
  ⟨4891218,5103657⟩,
  ⟨4890695,5103154⟩,
  ⟨4890173,5102651⟩,
  ⟨4889651,5102149⟩,
  ⟨4889130,5101648⟩,
  ⟨4888609,5101147⟩,
  ⟨4888089,5100646⟩,
  ⟨4887570,5100147⟩,
  ⟨4887052,5099647⟩,
  ⟨4886534,5099149⟩,
  ⟨4886016,5098651⟩,
  ⟨4885499,5098154⟩,
  ⟨4884983,5097657⟩,
  ⟨4884468,5097161⟩,
  ⟨4883953,5096666⟩,
  ⟨4883439,5096171⟩,
  ⟨4882925,5095677⟩
]

theorem screenB558500Block00736_00768 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00736 screenB558500Boundary00768 screenB558500Rows00736_00768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 736 screenB558500Rows00736_00768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows00768_00800 : List CellEndpoint := [
  ⟨4882412,5095183⟩,
  ⟨4881900,5094690⟩,
  ⟨4881388,5094197⟩,
  ⟨4880877,5093706⟩,
  ⟨4880366,5093214⟩,
  ⟨4879856,5092724⟩,
  ⟨4879347,5092234⟩,
  ⟨4878838,5091744⟩,
  ⟨4878330,5091255⟩,
  ⟨4877823,5090767⟩,
  ⟨4877316,5090279⟩,
  ⟨4876810,5089792⟩,
  ⟨4876304,5089305⟩,
  ⟨4875799,5088820⟩,
  ⟨4875294,5088334⟩,
  ⟨4874790,5087849⟩,
  ⟨4874287,5087365⟩,
  ⟨4873784,5086881⟩,
  ⟨4873282,5086398⟩,
  ⟨4872781,5085916⟩,
  ⟨4872280,5085434⟩,
  ⟨4871779,5084952⟩,
  ⟨4871280,5084471⟩,
  ⟨4870780,5083991⟩,
  ⟨4870282,5083512⟩,
  ⟨4869784,5083032⟩,
  ⟨4869286,5082554⟩,
  ⟨4868789,5082076⟩,
  ⟨4868293,5081598⟩,
  ⟨4867797,5081121⟩,
  ⟨4867302,5080645⟩,
  ⟨4866808,5080169⟩
]

theorem screenB558500Block00768_00800 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00768 screenB558500Boundary00800 screenB558500Rows00768_00800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 768 screenB558500Rows00768_00800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows00800_00832 : List CellEndpoint := [
  ⟨4866314,5079694⟩,
  ⟨4865820,5079219⟩,
  ⟨4865327,5078745⟩,
  ⟨4864835,5078272⟩,
  ⟨4864343,5077799⟩,
  ⟨4863852,5077326⟩,
  ⟨4863362,5076854⟩,
  ⟨4862872,5076383⟩,
  ⟨4862382,5075912⟩,
  ⟨4861893,5075442⟩,
  ⟨4861405,5074972⟩,
  ⟨4860917,5074503⟩,
  ⟨4860430,5074034⟩,
  ⟨4859943,5073566⟩,
  ⟨4859457,5073098⟩,
  ⟨4858971,5072631⟩,
  ⟨4858486,5072165⟩,
  ⟨4858002,5071699⟩,
  ⟨4857518,5071233⟩,
  ⟨4857034,5070768⟩,
  ⟨4856551,5070304⟩,
  ⟨4856069,5069840⟩,
  ⟨4855587,5069376⟩,
  ⟨4855106,5068913⟩,
  ⟨4854625,5068451⟩,
  ⟨4854145,5067989⟩,
  ⟨4853666,5067528⟩,
  ⟨4853187,5067067⟩,
  ⟨4852708,5066607⟩,
  ⟨4852230,5066147⟩,
  ⟨4851753,5065688⟩,
  ⟨4851276,5065229⟩
]

theorem screenB558500Block00800_00832 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00800 screenB558500Boundary00832 screenB558500Rows00800_00832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 800 screenB558500Rows00800_00832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows00832_00864 : List CellEndpoint := [
  ⟨4850799,5064771⟩,
  ⟨4850323,5064313⟩,
  ⟨4849848,5063856⟩,
  ⟨4849373,5063399⟩,
  ⟨4848899,5062943⟩,
  ⟨4848425,5062488⟩,
  ⟨4847952,5062033⟩,
  ⟨4847479,5061578⟩,
  ⟨4847007,5061124⟩,
  ⟨4846535,5060670⟩,
  ⟨4846064,5060217⟩,
  ⟨4845593,5059764⟩,
  ⟨4845123,5059312⟩,
  ⟨4844653,5058861⟩,
  ⟨4844184,5058409⟩,
  ⟨4843715,5057959⟩,
  ⟨4843247,5057509⟩,
  ⟨4842780,5057059⟩,
  ⟨4842313,5056610⟩,
  ⟨4841846,5056161⟩,
  ⟨4841380,5055713⟩,
  ⟨4840914,5055265⟩,
  ⟨4840449,5054818⟩,
  ⟨4839985,5054371⟩,
  ⟨4839521,5053925⟩,
  ⟨4839057,5053479⟩,
  ⟨4838594,5053034⟩,
  ⟨4838131,5052589⟩,
  ⟨4837669,5052145⟩,
  ⟨4837208,5051701⟩,
  ⟨4836747,5051258⟩,
  ⟨4836286,5050815⟩
]

theorem screenB558500Block00832_00864 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00832 screenB558500Boundary00864 screenB558500Rows00832_00864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 832 screenB558500Rows00832_00864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows00864_00896 : List CellEndpoint := [
  ⟨4835826,5050372⟩,
  ⟨4835366,5049930⟩,
  ⟨4834907,5049489⟩,
  ⟨4834448,5049048⟩,
  ⟨4833990,5048608⟩,
  ⟨4833533,5048168⟩,
  ⟨4833075,5047728⟩,
  ⟨4832619,5047289⟩,
  ⟨4832163,5046850⟩,
  ⟨4831707,5046412⟩,
  ⟨4831252,5045974⟩,
  ⟨4830797,5045537⟩,
  ⟨4830343,5045100⟩,
  ⟨4829889,5044664⟩,
  ⟨4829435,5044228⟩,
  ⟨4828982,5043793⟩,
  ⟨4828530,5043358⟩,
  ⟨4828078,5042924⟩,
  ⟨4827627,5042490⟩,
  ⟨4827176,5042056⟩,
  ⟨4826725,5041623⟩,
  ⟨4826275,5041190⟩,
  ⟨4825826,5040758⟩,
  ⟨4825377,5040326⟩,
  ⟨4824928,5039895⟩,
  ⟨4824480,5039464⟩,
  ⟨4824032,5039034⟩,
  ⟨4823585,5038604⟩,
  ⟨4823138,5038175⟩,
  ⟨4822692,5037746⟩,
  ⟨4822246,5037317⟩,
  ⟨4821801,5036889⟩
]

theorem screenB558500Block00864_00896 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00864 screenB558500Boundary00896 screenB558500Rows00864_00896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 864 screenB558500Rows00864_00896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows00896_00928 : List CellEndpoint := [
  ⟨4821356,5036461⟩,
  ⟨4820911,5036034⟩,
  ⟨4820467,5035607⟩,
  ⟨4820024,5035181⟩,
  ⟨4819581,5034755⟩,
  ⟨4819138,5034329⟩,
  ⟨4818696,5033904⟩,
  ⟨4818254,5033480⟩,
  ⟨4817813,5033055⟩,
  ⟨4817372,5032632⟩,
  ⟨4816931,5032208⟩,
  ⟨4816492,5031786⟩,
  ⟨4816052,5031363⟩,
  ⟨4815613,5030941⟩,
  ⟨4815174,5030520⟩,
  ⟨4814736,5030098⟩,
  ⟨4814298,5029678⟩,
  ⟨4813861,5029257⟩,
  ⟨4813424,5028838⟩,
  ⟨4812988,5028418⟩,
  ⟨4812552,5027999⟩,
  ⟨4812116,5027581⟩,
  ⟨4811681,5027162⟩,
  ⟨4811247,5026745⟩,
  ⟨4810813,5026327⟩,
  ⟨4810379,5025910⟩,
  ⟨4809945,5025494⟩,
  ⟨4809513,5025078⟩,
  ⟨4809080,5024662⟩,
  ⟨4808648,5024247⟩,
  ⟨4808216,5023832⟩,
  ⟨4807785,5023418⟩
]

theorem screenB558500Block00896_00928 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00896 screenB558500Boundary00928 screenB558500Rows00896_00928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 896 screenB558500Rows00896_00928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows00928_00960 : List CellEndpoint := [
  ⟨4807354,5023004⟩,
  ⟨4806924,5022590⟩,
  ⟨4806494,5022177⟩,
  ⟨4806065,5021765⟩,
  ⟨4805636,5021352⟩,
  ⟨4805207,5020940⟩,
  ⟨4804779,5020529⟩,
  ⟨4804351,5020118⟩,
  ⟨4803924,5019707⟩,
  ⟨4803497,5019297⟩,
  ⟨4803070,5018887⟩,
  ⟨4802644,5018477⟩,
  ⟨4802219,5018068⟩,
  ⟨4801793,5017660⟩,
  ⟨4801368,5017252⟩,
  ⟨4800944,5016844⟩,
  ⟨4800520,5016436⟩,
  ⟨4800096,5016029⟩,
  ⟨4799673,5015623⟩,
  ⟨4799250,5015216⟩,
  ⟨4798828,5014810⟩,
  ⟨4798406,5014405⟩,
  ⟨4797985,5014000⟩,
  ⟨4797563,5013595⟩,
  ⟨4797143,5013191⟩,
  ⟨4796722,5012787⟩,
  ⟨4796302,5012384⟩,
  ⟨4795883,5011981⟩,
  ⟨4795464,5011578⟩,
  ⟨4795045,5011176⟩,
  ⟨4794627,5010774⟩,
  ⟨4794209,5010372⟩
]

theorem screenB558500Block00928_00960 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00928 screenB558500Boundary00960 screenB558500Rows00928_00960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 928 screenB558500Rows00928_00960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows00960_00992 : List CellEndpoint := [
  ⟨4793791,5009971⟩,
  ⟨4793374,5009570⟩,
  ⟨4792958,5009170⟩,
  ⟨4792541,5008770⟩,
  ⟨4792125,5008370⟩,
  ⟨4791710,5007971⟩,
  ⟨4791295,5007572⟩,
  ⟨4790880,5007174⟩,
  ⟨4790466,5006776⟩,
  ⟨4790052,5006378⟩,
  ⟨4789638,5005981⟩,
  ⟨4789225,5005584⟩,
  ⟨4788813,5005187⟩,
  ⟨4788400,5004791⟩,
  ⟨4787988,5004396⟩,
  ⟨4787577,5004000⟩,
  ⟨4787165,5003605⟩,
  ⟨4786755,5003211⟩,
  ⟨4786344,5002816⟩,
  ⟨4785934,5002422⟩,
  ⟨4785525,5002029⟩,
  ⟨4785115,5001636⟩,
  ⟨4784707,5001243⟩,
  ⟨4784298,5000850⟩,
  ⟨4783890,5000458⟩,
  ⟨4783482,5000067⟩,
  ⟨4783075,4999675⟩,
  ⟨4782668,4999285⟩,
  ⟨4782261,4998894⟩,
  ⟨4781855,4998504⟩,
  ⟨4781449,4998114⟩,
  ⟨4781044,4997724⟩
]

theorem screenB558500Block00960_00992 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00960 screenB558500Boundary00992 screenB558500Rows00960_00992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 960 screenB558500Rows00960_00992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows00992_01024 : List CellEndpoint := [
  ⟨4780639,4997335⟩,
  ⟨4780234,4996947⟩,
  ⟨4779830,4996558⟩,
  ⟨4779426,4996170⟩,
  ⟨4779022,4995783⟩,
  ⟨4778619,4995395⟩,
  ⟨4778216,4995008⟩,
  ⟨4777814,4994622⟩,
  ⟨4777412,4994236⟩,
  ⟨4777010,4993850⟩,
  ⟨4776609,4993464⟩,
  ⟨4776208,4993079⟩,
  ⟨4775807,4992694⟩,
  ⟨4775407,4992310⟩,
  ⟨4775007,4991926⟩,
  ⟨4774608,4991542⟩,
  ⟨4774208,4991159⟩,
  ⟨4773810,4990776⟩,
  ⟨4773411,4990393⟩,
  ⟨4773013,4990011⟩,
  ⟨4772615,4989629⟩,
  ⟨4772218,4989247⟩,
  ⟨4771821,4988866⟩,
  ⟨4771425,4988485⟩,
  ⟨4771028,4988104⟩,
  ⟨4770632,4987724⟩,
  ⟨4770237,4987344⟩,
  ⟨4769842,4986965⟩,
  ⟨4769447,4986586⟩,
  ⟨4769053,4986207⟩,
  ⟨4768658,4985828⟩,
  ⟨4768265,4985450⟩
]

theorem screenB558500Block00992_01024 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00992 screenB558500Boundary01024 screenB558500Rows00992_01024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 992 screenB558500Rows00992_01024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows00000_00064 : List CellEndpoint := screenB558500Rows00000_00032++screenB558500Rows00032_00064
theorem screenB558500Block00000_00064 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00000 screenB558500Boundary00064 screenB558500Rows00000_00064 :=
  screenB558500Block00000_00032.append screenB558500Block00032_00064

def screenB558500Rows00064_00128 : List CellEndpoint := screenB558500Rows00064_00096++screenB558500Rows00096_00128
theorem screenB558500Block00064_00128 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00064 screenB558500Boundary00128 screenB558500Rows00064_00128 :=
  screenB558500Block00064_00096.append screenB558500Block00096_00128

def screenB558500Rows00000_00128 : List CellEndpoint := screenB558500Rows00000_00064++screenB558500Rows00064_00128
theorem screenB558500Block00000_00128 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00000 screenB558500Boundary00128 screenB558500Rows00000_00128 :=
  screenB558500Block00000_00064.append screenB558500Block00064_00128

def screenB558500Rows00128_00192 : List CellEndpoint := screenB558500Rows00128_00160++screenB558500Rows00160_00192
theorem screenB558500Block00128_00192 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00128 screenB558500Boundary00192 screenB558500Rows00128_00192 :=
  screenB558500Block00128_00160.append screenB558500Block00160_00192

def screenB558500Rows00192_00256 : List CellEndpoint := screenB558500Rows00192_00224++screenB558500Rows00224_00256
theorem screenB558500Block00192_00256 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00192 screenB558500Boundary00256 screenB558500Rows00192_00256 :=
  screenB558500Block00192_00224.append screenB558500Block00224_00256

def screenB558500Rows00128_00256 : List CellEndpoint := screenB558500Rows00128_00192++screenB558500Rows00192_00256
theorem screenB558500Block00128_00256 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00128 screenB558500Boundary00256 screenB558500Rows00128_00256 :=
  screenB558500Block00128_00192.append screenB558500Block00192_00256

def screenB558500Rows00000_00256 : List CellEndpoint := screenB558500Rows00000_00128++screenB558500Rows00128_00256
theorem screenB558500Block00000_00256 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00000 screenB558500Boundary00256 screenB558500Rows00000_00256 :=
  screenB558500Block00000_00128.append screenB558500Block00128_00256

def screenB558500Rows00256_00320 : List CellEndpoint := screenB558500Rows00256_00288++screenB558500Rows00288_00320
theorem screenB558500Block00256_00320 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00256 screenB558500Boundary00320 screenB558500Rows00256_00320 :=
  screenB558500Block00256_00288.append screenB558500Block00288_00320

def screenB558500Rows00320_00384 : List CellEndpoint := screenB558500Rows00320_00352++screenB558500Rows00352_00384
theorem screenB558500Block00320_00384 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00320 screenB558500Boundary00384 screenB558500Rows00320_00384 :=
  screenB558500Block00320_00352.append screenB558500Block00352_00384

def screenB558500Rows00256_00384 : List CellEndpoint := screenB558500Rows00256_00320++screenB558500Rows00320_00384
theorem screenB558500Block00256_00384 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00256 screenB558500Boundary00384 screenB558500Rows00256_00384 :=
  screenB558500Block00256_00320.append screenB558500Block00320_00384

def screenB558500Rows00384_00448 : List CellEndpoint := screenB558500Rows00384_00416++screenB558500Rows00416_00448
theorem screenB558500Block00384_00448 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00384 screenB558500Boundary00448 screenB558500Rows00384_00448 :=
  screenB558500Block00384_00416.append screenB558500Block00416_00448

def screenB558500Rows00448_00512 : List CellEndpoint := screenB558500Rows00448_00480++screenB558500Rows00480_00512
theorem screenB558500Block00448_00512 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00448 screenB558500Boundary00512 screenB558500Rows00448_00512 :=
  screenB558500Block00448_00480.append screenB558500Block00480_00512

def screenB558500Rows00384_00512 : List CellEndpoint := screenB558500Rows00384_00448++screenB558500Rows00448_00512
theorem screenB558500Block00384_00512 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00384 screenB558500Boundary00512 screenB558500Rows00384_00512 :=
  screenB558500Block00384_00448.append screenB558500Block00448_00512

def screenB558500Rows00256_00512 : List CellEndpoint := screenB558500Rows00256_00384++screenB558500Rows00384_00512
theorem screenB558500Block00256_00512 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00256 screenB558500Boundary00512 screenB558500Rows00256_00512 :=
  screenB558500Block00256_00384.append screenB558500Block00384_00512

def screenB558500Rows00000_00512 : List CellEndpoint := screenB558500Rows00000_00256++screenB558500Rows00256_00512
theorem screenB558500Block00000_00512 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00000 screenB558500Boundary00512 screenB558500Rows00000_00512 :=
  screenB558500Block00000_00256.append screenB558500Block00256_00512

def screenB558500Rows00512_00576 : List CellEndpoint := screenB558500Rows00512_00544++screenB558500Rows00544_00576
theorem screenB558500Block00512_00576 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00512 screenB558500Boundary00576 screenB558500Rows00512_00576 :=
  screenB558500Block00512_00544.append screenB558500Block00544_00576

def screenB558500Rows00576_00640 : List CellEndpoint := screenB558500Rows00576_00608++screenB558500Rows00608_00640
theorem screenB558500Block00576_00640 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00576 screenB558500Boundary00640 screenB558500Rows00576_00640 :=
  screenB558500Block00576_00608.append screenB558500Block00608_00640

def screenB558500Rows00512_00640 : List CellEndpoint := screenB558500Rows00512_00576++screenB558500Rows00576_00640
theorem screenB558500Block00512_00640 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00512 screenB558500Boundary00640 screenB558500Rows00512_00640 :=
  screenB558500Block00512_00576.append screenB558500Block00576_00640

def screenB558500Rows00640_00704 : List CellEndpoint := screenB558500Rows00640_00672++screenB558500Rows00672_00704
theorem screenB558500Block00640_00704 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00640 screenB558500Boundary00704 screenB558500Rows00640_00704 :=
  screenB558500Block00640_00672.append screenB558500Block00672_00704

def screenB558500Rows00704_00768 : List CellEndpoint := screenB558500Rows00704_00736++screenB558500Rows00736_00768
theorem screenB558500Block00704_00768 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00704 screenB558500Boundary00768 screenB558500Rows00704_00768 :=
  screenB558500Block00704_00736.append screenB558500Block00736_00768

def screenB558500Rows00640_00768 : List CellEndpoint := screenB558500Rows00640_00704++screenB558500Rows00704_00768
theorem screenB558500Block00640_00768 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00640 screenB558500Boundary00768 screenB558500Rows00640_00768 :=
  screenB558500Block00640_00704.append screenB558500Block00704_00768

def screenB558500Rows00512_00768 : List CellEndpoint := screenB558500Rows00512_00640++screenB558500Rows00640_00768
theorem screenB558500Block00512_00768 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00512 screenB558500Boundary00768 screenB558500Rows00512_00768 :=
  screenB558500Block00512_00640.append screenB558500Block00640_00768

def screenB558500Rows00768_00832 : List CellEndpoint := screenB558500Rows00768_00800++screenB558500Rows00800_00832
theorem screenB558500Block00768_00832 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00768 screenB558500Boundary00832 screenB558500Rows00768_00832 :=
  screenB558500Block00768_00800.append screenB558500Block00800_00832

def screenB558500Rows00832_00896 : List CellEndpoint := screenB558500Rows00832_00864++screenB558500Rows00864_00896
theorem screenB558500Block00832_00896 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00832 screenB558500Boundary00896 screenB558500Rows00832_00896 :=
  screenB558500Block00832_00864.append screenB558500Block00864_00896

def screenB558500Rows00768_00896 : List CellEndpoint := screenB558500Rows00768_00832++screenB558500Rows00832_00896
theorem screenB558500Block00768_00896 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00768 screenB558500Boundary00896 screenB558500Rows00768_00896 :=
  screenB558500Block00768_00832.append screenB558500Block00832_00896

def screenB558500Rows00896_00960 : List CellEndpoint := screenB558500Rows00896_00928++screenB558500Rows00928_00960
theorem screenB558500Block00896_00960 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00896 screenB558500Boundary00960 screenB558500Rows00896_00960 :=
  screenB558500Block00896_00928.append screenB558500Block00928_00960

def screenB558500Rows00960_01024 : List CellEndpoint := screenB558500Rows00960_00992++screenB558500Rows00992_01024
theorem screenB558500Block00960_01024 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00960 screenB558500Boundary01024 screenB558500Rows00960_01024 :=
  screenB558500Block00960_00992.append screenB558500Block00992_01024

def screenB558500Rows00896_01024 : List CellEndpoint := screenB558500Rows00896_00960++screenB558500Rows00960_01024
theorem screenB558500Block00896_01024 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00896 screenB558500Boundary01024 screenB558500Rows00896_01024 :=
  screenB558500Block00896_00960.append screenB558500Block00960_01024

def screenB558500Rows00768_01024 : List CellEndpoint := screenB558500Rows00768_00896++screenB558500Rows00896_01024
theorem screenB558500Block00768_01024 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00768 screenB558500Boundary01024 screenB558500Rows00768_01024 :=
  screenB558500Block00768_00896.append screenB558500Block00896_01024

def screenB558500Rows00512_01024 : List CellEndpoint := screenB558500Rows00512_00768++screenB558500Rows00768_01024
theorem screenB558500Block00512_01024 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00512 screenB558500Boundary01024 screenB558500Rows00512_01024 :=
  screenB558500Block00512_00768.append screenB558500Block00768_01024

def screenB558500Rows00000_01024 : List CellEndpoint := screenB558500Rows00000_00512++screenB558500Rows00512_01024
theorem screenB558500Block00000_01024 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00000 screenB558500Boundary01024 screenB558500Rows00000_01024 :=
  screenB558500Block00000_00512.append screenB558500Block00512_01024

end V8.RealModel.ScreenGrid
