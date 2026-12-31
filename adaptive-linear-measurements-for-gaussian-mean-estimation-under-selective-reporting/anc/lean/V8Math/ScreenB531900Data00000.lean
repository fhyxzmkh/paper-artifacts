import V8Math.ScreenB531900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridScaledChecks

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB531900Rows00000_00032 : List CellEndpoint := [
  ⟨7044465,8000000⟩,
  ⟨6848804,7195886⟩,
  ⟨6731817,7004299⟩,
  ⟨6647615,6889851⟩,
  ⟨6581592,6807527⟩,
  ⟨6527173,6743007⟩,
  ⟨6480820,6689847⟩,
  ⟨6440409,6644583⟩,
  ⟨6404562,6605133⟩,
  ⟨6372333,6570147⟩,
  ⟨6343043,6538698⟩,
  ⟨6316190,6510125⟩,
  ⟨6291390,6483934⟩,
  ⟨6268347,6459751⟩,
  ⟨6246820,6437283⟩,
  ⟨6226620,6416299⟩,
  ⟨6207587,6396610⟩,
  ⟨6189591,6378062⟩,
  ⟨6172523,6360527⟩,
  ⟨6156288,6343897⟩,
  ⟨6140808,6328083⟩,
  ⟨6126013,6313005⟩,
  ⟨6111844,6298596⟩,
  ⟨6098249,6284799⟩,
  ⟨6085182,6271561⟩,
  ⟨6072602,6258839⟩,
  ⟨6060474,6246593⟩,
  ⟨6048765,6234787⟩,
  ⟨6037446,6223391⟩,
  ⟨6026492,6212375⟩,
  ⟨6015879,6201716⟩,
  ⟨6005586,6191389⟩
]

theorem screenB531900Block00000_00032 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00000 screenB531900Boundary00032 screenB531900Rows00000_00032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 0 screenB531900Rows00000_00032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows00032_00064 : List CellEndpoint := [
  ⟨5995593,6181374⟩,
  ⟨5985884,6171653⟩,
  ⟨5976442,6162208⟩,
  ⟨5967253,6153024⟩,
  ⟨5958302,6144086⟩,
  ⟨5949577,6135381⟩,
  ⟨5941068,6126897⟩,
  ⟨5932763,6118622⟩,
  ⟨5924652,6110547⟩,
  ⟨5916727,6102661⟩,
  ⟨5908978,6094956⟩,
  ⟨5901398,6087423⟩,
  ⟨5893980,6080055⟩,
  ⟨5886716,6072844⟩,
  ⟨5879600,6065784⟩,
  ⟨5872626,6058868⟩,
  ⟨5865788,6052090⟩,
  ⟨5859081,6045445⟩,
  ⟨5852500,6038928⟩,
  ⟨5846039,6032533⟩,
  ⟨5839695,6026256⟩,
  ⟨5833464,6020093⟩,
  ⟨5827340,6014039⟩,
  ⟨5821321,6008090⟩,
  ⟨5815403,6002244⟩,
  ⟨5809582,5996495⟩,
  ⟨5803855,5990841⟩,
  ⟨5798219,5985279⟩,
  ⟨5792672,5979806⟩,
  ⟨5787209,5974418⟩,
  ⟨5781830,5969114⟩,
  ⟨5776530,5963890⟩
]

theorem screenB531900Block00032_00064 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00032 screenB531900Boundary00064 screenB531900Rows00032_00064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 32 screenB531900Rows00032_00064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows00064_00096 : List CellEndpoint := [
  ⟨5771308,5958744⟩,
  ⟨5766161,5953674⟩,
  ⟨5761088,5948677⟩,
  ⟨5756085,5943751⟩,
  ⟨5751152,5938895⟩,
  ⟨5746285,5934106⟩,
  ⟨5741484,5929382⟩,
  ⟨5736746,5924721⟩,
  ⟨5732070,5920123⟩,
  ⟨5727454,5915584⟩,
  ⟨5722897,5911104⟩,
  ⟨5718396,5906681⟩,
  ⟨5713951,5902314⟩,
  ⟨5709560,5898000⟩,
  ⟨5705222,5893739⟩,
  ⟨5700936,5889530⟩,
  ⟨5696700,5885371⟩,
  ⟨5692512,5881261⟩,
  ⟨5688373,5877198⟩,
  ⟨5684281,5873182⟩,
  ⟨5680234,5869212⟩,
  ⟨5676232,5865286⟩,
  ⟨5672273,5861404⟩,
  ⟨5668357,5857564⟩,
  ⟨5664483,5853765⟩,
  ⟨5660650,5850008⟩,
  ⟨5656856,5846290⟩,
  ⟨5653102,5842611⟩,
  ⟨5649386,5838969⟩,
  ⟨5645707,5835366⟩,
  ⟨5642065,5831798⟩,
  ⟨5638460,5828267⟩
]

theorem screenB531900Block00064_00096 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00064 screenB531900Boundary00096 screenB531900Rows00064_00096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 64 screenB531900Rows00064_00096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows00096_00128 : List CellEndpoint := [
  ⟨5634889,5824770⟩,
  ⟨5631353,5821307⟩,
  ⟨5627850,5817879⟩,
  ⟨5624381,5814483⟩,
  ⟨5620945,5811119⟩,
  ⟨5617540,5807787⟩,
  ⟨5614166,5804486⟩,
  ⟨5610824,5801216⟩,
  ⟨5607511,5797975⟩,
  ⟨5604228,5794764⟩,
  ⟨5600974,5791581⟩,
  ⟨5597748,5788427⟩,
  ⟨5594551,5785301⟩,
  ⟨5591381,5782201⟩,
  ⟨5588238,5779129⟩,
  ⟨5585122,5776082⟩,
  ⟨5582031,5773062⟩,
  ⟨5578966,5770067⟩,
  ⟨5575927,5767097⟩,
  ⟨5572912,5764151⟩,
  ⟨5569922,5761230⟩,
  ⟨5566955,5758332⟩,
  ⟨5564012,5755457⟩,
  ⟨5561093,5752606⟩,
  ⟨5558196,5749777⟩,
  ⟨5555321,5746970⟩,
  ⟨5552469,5744185⟩,
  ⟨5549638,5741421⟩,
  ⟨5546829,5738678⟩,
  ⟨5544041,5735957⟩,
  ⟨5541273,5733256⟩,
  ⟨5538526,5730574⟩
]

theorem screenB531900Block00096_00128 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00096 screenB531900Boundary00128 screenB531900Rows00096_00128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 96 screenB531900Rows00096_00128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows00128_00160 : List CellEndpoint := [
  ⟨5535799,5727913⟩,
  ⟨5533092,5725272⟩,
  ⟨5530404,5722649⟩,
  ⟨5527736,5720046⟩,
  ⟨5525086,5717461⟩,
  ⟨5522456,5714895⟩,
  ⟨5519843,5712347⟩,
  ⟨5517249,5709816⟩,
  ⟨5514672,5707304⟩,
  ⟨5512114,5704808⟩,
  ⟨5509572,5702330⟩,
  ⟨5507048,5699869⟩,
  ⟨5504540,5697424⟩,
  ⟨5502050,5694996⟩,
  ⟨5499575,5692584⟩,
  ⟨5497117,5690188⟩,
  ⟨5494675,5687808⟩,
  ⟨5492248,5685443⟩,
  ⟨5489838,5683094⟩,
  ⟨5487442,5680759⟩,
  ⟨5485062,5678440⟩,
  ⟨5482696,5676135⟩,
  ⟨5480346,5673845⟩,
  ⟨5478010,5671569⟩,
  ⟨5475688,5669308⟩,
  ⟨5473381,5667060⟩,
  ⟨5471087,5664826⟩,
  ⟨5468808,5662606⟩,
  ⟨5466542,5660400⟩,
  ⟨5464289,5658206⟩,
  ⟨5462050,5656026⟩,
  ⟨5459824,5653859⟩
]

theorem screenB531900Block00128_00160 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00128 screenB531900Boundary00160 screenB531900Rows00128_00160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 128 screenB531900Rows00128_00160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows00160_00192 : List CellEndpoint := [
  ⟨5457612,5651704⟩,
  ⟨5455412,5649562⟩,
  ⟨5453224,5647433⟩,
  ⟨5451050,5645316⟩,
  ⟨5448887,5643211⟩,
  ⟨5446737,5641118⟩,
  ⟨5444599,5639038⟩,
  ⟨5442474,5636969⟩,
  ⟨5440359,5634911⟩,
  ⟨5438257,5632865⟩,
  ⟨5436166,5630831⟩,
  ⟨5434087,5628808⟩,
  ⟨5432019,5626795⟩,
  ⟨5429962,5624794⟩,
  ⟨5427916,5622804⟩,
  ⟨5425881,5620824⟩,
  ⟨5423857,5618855⟩,
  ⟨5421844,5616897⟩,
  ⟨5419841,5614949⟩,
  ⟨5417849,5613011⟩,
  ⟨5415867,5611084⟩,
  ⟨5413895,5609166⟩,
  ⟨5411934,5607259⟩,
  ⟨5409982,5605361⟩,
  ⟨5408040,5603473⟩,
  ⟨5406109,5601595⟩,
  ⟨5404186,5599726⟩,
  ⟨5402274,5597867⟩,
  ⟨5400371,5596016⟩,
  ⟨5398477,5594176⟩,
  ⟨5396593,5592344⟩,
  ⟨5394718,5590521⟩
]

theorem screenB531900Block00160_00192 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00160 screenB531900Boundary00192 screenB531900Rows00160_00192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 160 screenB531900Rows00160_00192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows00192_00224 : List CellEndpoint := [
  ⟨5392852,5588708⟩,
  ⟨5390995,5586903⟩,
  ⟨5389148,5585107⟩,
  ⟨5387309,5583320⟩,
  ⟨5385478,5581541⟩,
  ⟨5383657,5579771⟩,
  ⟨5381844,5578009⟩,
  ⟨5380039,5576256⟩,
  ⟨5378243,5574511⟩,
  ⟨5376456,5572774⟩,
  ⟨5374676,5571045⟩,
  ⟨5372905,5569324⟩,
  ⟨5371142,5567612⟩,
  ⟨5369387,5565907⟩,
  ⟨5367640,5564209⟩,
  ⟨5365901,5562520⟩,
  ⟨5364169,5560838⟩,
  ⟨5362446,5559164⟩,
  ⟨5360730,5557498⟩,
  ⟨5359021,5555839⟩,
  ⟨5357320,5554187⟩,
  ⟨5355627,5552542⟩,
  ⟨5353941,5550905⟩,
  ⟨5352262,5549275⟩,
  ⟨5350591,5547652⟩,
  ⟨5348927,5546036⟩,
  ⟨5347270,5544427⟩,
  ⟨5345620,5542825⟩,
  ⟨5343977,5541230⟩,
  ⟨5342341,5539642⟩,
  ⟨5340712,5538060⟩,
  ⟨5339089,5536486⟩
]

theorem screenB531900Block00192_00224 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00192 screenB531900Boundary00224 screenB531900Rows00192_00224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 192 screenB531900Rows00192_00224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows00224_00256 : List CellEndpoint := [
  ⟨5337474,5534917⟩,
  ⟨5335865,5533356⟩,
  ⟨5334263,5531800⟩,
  ⟨5332667,5530252⟩,
  ⟨5331078,5528709⟩,
  ⟨5329495,5527174⟩,
  ⟨5327919,5525644⟩,
  ⟨5326349,5524120⟩,
  ⟨5324786,5522603⟩,
  ⟨5323229,5521092⟩,
  ⟨5321678,5519587⟩,
  ⟨5320133,5518088⟩,
  ⟨5318594,5516595⟩,
  ⟨5317062,5515108⟩,
  ⟨5315535,5513627⟩,
  ⟨5314014,5512152⟩,
  ⟨5312500,5510682⟩,
  ⟨5310991,5509218⟩,
  ⟨5309488,5507760⟩,
  ⟨5307990,5506308⟩,
  ⟨5306499,5504861⟩,
  ⟨5305013,5503419⟩,
  ⟨5303533,5501984⟩,
  ⟨5302058,5500553⟩,
  ⟨5300589,5499128⟩,
  ⟨5299125,5497709⟩,
  ⟨5297667,5496295⟩,
  ⟨5296215,5494886⟩,
  ⟨5294767,5493482⟩,
  ⟨5293325,5492084⟩,
  ⟨5291889,5490691⟩,
  ⟨5290457,5489303⟩
]

theorem screenB531900Block00224_00256 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00224 screenB531900Boundary00256 screenB531900Rows00224_00256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 224 screenB531900Rows00224_00256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows00256_00288 : List CellEndpoint := [
  ⟨5289031,5487920⟩,
  ⟨5287610,5486542⟩,
  ⟨5286194,5485169⟩,
  ⟨5284783,5483801⟩,
  ⟨5283378,5482439⟩,
  ⟨5281977,5481081⟩,
  ⟨5280581,5479727⟩,
  ⟨5279191,5478379⟩,
  ⟨5277805,5477036⟩,
  ⟨5276424,5475697⟩,
  ⟨5275048,5474363⟩,
  ⟨5273676,5473034⟩,
  ⟨5272310,5471709⟩,
  ⟨5270948,5470389⟩,
  ⟨5269591,5469074⟩,
  ⟨5268239,5467763⟩,
  ⟨5266891,5466457⟩,
  ⟨5265548,5465155⟩,
  ⟨5264209,5463858⟩,
  ⟨5262875,5462565⟩,
  ⟨5261546,5461277⟩,
  ⟨5260221,5459993⟩,
  ⟨5258900,5458713⟩,
  ⟨5257584,5457438⟩,
  ⟨5256272,5456166⟩,
  ⟨5254965,5454900⟩,
  ⟨5253661,5453637⟩,
  ⟨5252363,5452379⟩,
  ⟨5251068,5451124⟩,
  ⟨5249778,5449874⟩,
  ⟨5248492,5448628⟩,
  ⟨5247210,5447386⟩
]

theorem screenB531900Block00256_00288 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00256 screenB531900Boundary00288 screenB531900Rows00256_00288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 256 screenB531900Rows00256_00288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows00288_00320 : List CellEndpoint := [
  ⟨5245932,5446148⟩,
  ⟨5244658,5444914⟩,
  ⟨5243389,5443685⟩,
  ⟨5242123,5442459⟩,
  ⟨5240862,5441237⟩,
  ⟨5239604,5440019⟩,
  ⟨5238351,5438805⟩,
  ⟨5237101,5437594⟩,
  ⟨5235856,5436388⟩,
  ⟨5234614,5435185⟩,
  ⟨5233376,5433986⟩,
  ⟨5232142,5432791⟩,
  ⟨5230912,5431600⟩,
  ⟨5229686,5430413⟩,
  ⟨5228464,5429229⟩,
  ⟨5227245,5428048⟩,
  ⟨5226030,5426872⟩,
  ⟨5224819,5425699⟩,
  ⟨5223611,5424530⟩,
  ⟨5222407,5423364⟩,
  ⟨5221207,5422202⟩,
  ⟨5220010,5421043⟩,
  ⟨5218817,5419888⟩,
  ⟨5217628,5418736⟩,
  ⟨5216442,5417588⟩,
  ⟨5215260,5416443⟩,
  ⟨5214081,5415302⟩,
  ⟨5212905,5414164⟩,
  ⟨5211733,5413030⟩,
  ⟨5210565,5411898⟩,
  ⟨5209400,5410771⟩,
  ⟨5208238,5409646⟩
]

theorem screenB531900Block00288_00320 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00288 screenB531900Boundary00320 screenB531900Rows00288_00320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 288 screenB531900Rows00288_00320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows00320_00352 : List CellEndpoint := [
  ⟨5207080,5408525⟩,
  ⟨5205925,5407407⟩,
  ⟨5204773,5406292⟩,
  ⟨5203625,5405181⟩,
  ⟨5202480,5404073⟩,
  ⟨5201339,5402968⟩,
  ⟨5200200,5401866⟩,
  ⟨5199065,5400767⟩,
  ⟨5197933,5399672⟩,
  ⟨5196804,5398579⟩,
  ⟨5195679,5397490⟩,
  ⟨5194557,5396404⟩,
  ⟨5193437,5395321⟩,
  ⟨5192321,5394241⟩,
  ⟨5191208,5393164⟩,
  ⟨5190098,5392090⟩,
  ⟨5188992,5391019⟩,
  ⟨5187888,5389951⟩,
  ⟨5186787,5388885⟩,
  ⟨5185690,5387823⟩,
  ⟨5184595,5386764⟩,
  ⟨5183503,5385708⟩,
  ⟨5182415,5384655⟩,
  ⟨5181329,5383604⟩,
  ⟨5180246,5382556⟩,
  ⟨5179166,5381512⟩,
  ⟨5178089,5380470⟩,
  ⟨5177015,5379431⟩,
  ⟨5175944,5378394⟩,
  ⟨5174875,5377361⟩,
  ⟨5173810,5376330⟩,
  ⟨5172747,5375302⟩
]

theorem screenB531900Block00320_00352 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00320 screenB531900Boundary00352 screenB531900Rows00320_00352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 320 screenB531900Rows00320_00352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows00352_00384 : List CellEndpoint := [
  ⟨5171687,5374277⟩,
  ⟨5170630,5373254⟩,
  ⟨5169576,5372235⟩,
  ⟨5168524,5371217⟩,
  ⟨5167476,5370203⟩,
  ⟨5166430,5369191⟩,
  ⟨5165386,5368182⟩,
  ⟨5164346,5367176⟩,
  ⟨5163308,5366172⟩,
  ⟨5162273,5365170⟩,
  ⟨5161240,5364172⟩,
  ⟨5160210,5363176⟩,
  ⟨5159183,5362182⟩,
  ⟨5158158,5361191⟩,
  ⟨5157136,5360203⟩,
  ⟨5156116,5359217⟩,
  ⟨5155100,5358234⟩,
  ⟨5154085,5357253⟩,
  ⟨5153073,5356274⟩,
  ⟨5152064,5355298⟩,
  ⟨5151057,5354325⟩,
  ⟨5150053,5353354⟩,
  ⟨5149051,5352385⟩,
  ⟨5148052,5351419⟩,
  ⟨5147055,5350455⟩,
  ⟨5146061,5349494⟩,
  ⟨5145069,5348535⟩,
  ⟨5144080,5347578⟩,
  ⟨5143093,5346624⟩,
  ⟨5142108,5345672⟩,
  ⟨5141126,5344723⟩,
  ⟨5140146,5343776⟩
]

theorem screenB531900Block00352_00384 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00352 screenB531900Boundary00384 screenB531900Rows00352_00384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 352 screenB531900Rows00352_00384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows00384_00416 : List CellEndpoint := [
  ⟨5139169,5342831⟩,
  ⟨5138194,5341888⟩,
  ⟨5137221,5340948⟩,
  ⟨5136251,5340010⟩,
  ⟨5135283,5339074⟩,
  ⟨5134317,5338140⟩,
  ⟨5133354,5337209⟩,
  ⟨5132392,5336280⟩,
  ⟨5131434,5335353⟩,
  ⟨5130477,5334429⟩,
  ⟨5129523,5333506⟩,
  ⟨5128571,5332586⟩,
  ⟨5127621,5331668⟩,
  ⟨5126673,5330752⟩,
  ⟨5125728,5329838⟩,
  ⟨5124785,5328927⟩,
  ⟨5123844,5328017⟩,
  ⟨5122905,5327110⟩,
  ⟨5121968,5326205⟩,
  ⟨5121034,5325302⟩,
  ⟨5120101,5324401⟩,
  ⟨5119171,5323502⟩,
  ⟨5118243,5322605⟩,
  ⟨5117317,5321710⟩,
  ⟨5116393,5320818⟩,
  ⟨5115471,5319927⟩,
  ⟨5114552,5319038⟩,
  ⟨5113634,5318152⟩,
  ⟨5112719,5317267⟩,
  ⟨5111805,5316384⟩,
  ⟨5110894,5315504⟩,
  ⟨5109985,5314625⟩
]

theorem screenB531900Block00384_00416 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00384 screenB531900Boundary00416 screenB531900Rows00384_00416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 384 screenB531900Rows00384_00416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows00416_00448 : List CellEndpoint := [
  ⟨5109077,5313749⟩,
  ⟨5108172,5312874⟩,
  ⟨5107269,5312001⟩,
  ⟨5106367,5311131⟩,
  ⟨5105468,5310262⟩,
  ⟨5104571,5309395⟩,
  ⟨5103676,5308530⟩,
  ⟨5102782,5307667⟩,
  ⟨5101891,5306806⟩,
  ⟨5101001,5305947⟩,
  ⟨5100114,5305089⟩,
  ⟨5099228,5304234⟩,
  ⟨5098345,5303380⟩,
  ⟨5097463,5302528⟩,
  ⟨5096583,5301679⟩,
  ⟨5095705,5300831⟩,
  ⟨5094829,5299984⟩,
  ⟨5093955,5299140⟩,
  ⟨5093083,5298298⟩,
  ⟨5092213,5297457⟩,
  ⟨5091344,5296618⟩,
  ⟨5090477,5295781⟩,
  ⟨5089612,5294945⟩,
  ⟨5088749,5294112⟩,
  ⟨5087888,5293280⟩,
  ⟨5087029,5292450⟩,
  ⟨5086171,5291622⟩,
  ⟨5085315,5290795⟩,
  ⟨5084461,5289971⟩,
  ⟨5083609,5289148⟩,
  ⟨5082759,5288326⟩,
  ⟨5081910,5287507⟩
]

theorem screenB531900Block00416_00448 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00416 screenB531900Boundary00448 screenB531900Rows00416_00448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 416 screenB531900Rows00416_00448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows00448_00480 : List CellEndpoint := [
  ⟨5081063,5286689⟩,
  ⟨5080218,5285873⟩,
  ⟨5079375,5285058⟩,
  ⟨5078533,5284246⟩,
  ⟨5077693,5283435⟩,
  ⟨5076855,5282625⟩,
  ⟨5076018,5281817⟩,
  ⟨5075183,5281011⟩,
  ⟨5074350,5280207⟩,
  ⟨5073519,5279404⟩,
  ⟨5072689,5278603⟩,
  ⟨5071861,5277804⟩,
  ⟨5071035,5277006⟩,
  ⟨5070210,5276209⟩,
  ⟨5069387,5275415⟩,
  ⟨5068566,5274622⟩,
  ⟨5067746,5273830⟩,
  ⟨5066928,5273040⟩,
  ⟨5066111,5272252⟩,
  ⟨5065296,5271466⟩,
  ⟨5064483,5270680⟩,
  ⟨5063671,5269897⟩,
  ⟨5062861,5269115⟩,
  ⟨5062053,5268335⟩,
  ⟨5061246,5267556⟩,
  ⟨5060441,5266778⟩,
  ⟨5059637,5266003⟩,
  ⟨5058835,5265228⟩,
  ⟨5058035,5264456⟩,
  ⟨5057236,5263684⟩,
  ⟨5056438,5262915⟩,
  ⟨5055642,5262146⟩
]

theorem screenB531900Block00448_00480 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00448 screenB531900Boundary00480 screenB531900Rows00448_00480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 448 screenB531900Rows00448_00480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows00480_00512 : List CellEndpoint := [
  ⟨5054848,5261380⟩,
  ⟨5054055,5260614⟩,
  ⟨5053264,5259851⟩,
  ⟨5052474,5259088⟩,
  ⟨5051686,5258328⟩,
  ⟨5050899,5257568⟩,
  ⟨5050114,5256810⟩,
  ⟨5049330,5256054⟩,
  ⟨5048548,5255299⟩,
  ⟨5047767,5254546⟩,
  ⟨5046988,5253793⟩,
  ⟨5046210,5253043⟩,
  ⟨5045434,5252294⟩,
  ⟨5044659,5251546⟩,
  ⟨5043885,5250799⟩,
  ⟨5043113,5250054⟩,
  ⟨5042343,5249311⟩,
  ⟨5041574,5248569⟩,
  ⟨5040806,5247828⟩,
  ⟨5040040,5247089⟩,
  ⟨5039275,5246351⟩,
  ⟨5038512,5245614⟩,
  ⟨5037750,5244879⟩,
  ⟨5036989,5244145⟩,
  ⟨5036230,5243412⟩,
  ⟨5035472,5242681⟩,
  ⟨5034716,5241951⟩,
  ⟨5033961,5241223⟩,
  ⟨5033207,5240496⟩,
  ⟨5032455,5239770⟩,
  ⟨5031704,5239045⟩,
  ⟨5030955,5238322⟩
]

theorem screenB531900Block00480_00512 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00480 screenB531900Boundary00512 screenB531900Rows00480_00512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 480 screenB531900Rows00480_00512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows00512_00544 : List CellEndpoint := [
  ⟨5030206,5237600⟩,
  ⟨5029460,5236880⟩,
  ⟨5028714,5236161⟩,
  ⟨5027970,5235443⟩,
  ⟨5027227,5234726⟩,
  ⟨5026486,5234011⟩,
  ⟨5025746,5233297⟩,
  ⟨5025007,5232584⟩,
  ⟨5024270,5231873⟩,
  ⟨5023533,5231163⟩,
  ⟨5022799,5230454⟩,
  ⟨5022065,5229746⟩,
  ⟨5021333,5229040⟩,
  ⟨5020602,5228335⟩,
  ⟨5019872,5227631⟩,
  ⟨5019144,5226928⟩,
  ⟨5018417,5226227⟩,
  ⟨5017691,5225527⟩,
  ⟨5016966,5224828⟩,
  ⟨5016243,5224130⟩,
  ⟨5015521,5223434⟩,
  ⟨5014800,5222739⟩,
  ⟨5014081,5222045⟩,
  ⟨5013362,5221352⟩,
  ⟨5012645,5220660⟩,
  ⟨5011930,5219970⟩,
  ⟨5011215,5219281⟩,
  ⟨5010502,5218593⟩,
  ⟨5009790,5217906⟩,
  ⟨5009079,5217220⟩,
  ⟨5008369,5216536⟩,
  ⟨5007661,5215853⟩
]

theorem screenB531900Block00512_00544 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00512 screenB531900Boundary00544 screenB531900Rows00512_00544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 512 screenB531900Rows00512_00544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows00544_00576 : List CellEndpoint := [
  ⟨5006953,5215171⟩,
  ⟨5006247,5214490⟩,
  ⟨5005543,5213810⟩,
  ⟨5004839,5213132⟩,
  ⟨5004137,5212454⟩,
  ⟨5003435,5211778⟩,
  ⟨5002735,5211103⟩,
  ⟨5002036,5210429⟩,
  ⟨5001339,5209756⟩,
  ⟨5000642,5209084⟩,
  ⟨4999947,5208414⟩,
  ⟨4999252,5207744⟩,
  ⟨4998559,5207076⟩,
  ⟨4997867,5206409⟩,
  ⟨4997177,5205743⟩,
  ⟨4996487,5205078⟩,
  ⟨4995798,5204414⟩,
  ⟨4995111,5203751⟩,
  ⟨4994425,5203090⟩,
  ⟨4993740,5202429⟩,
  ⟨4993056,5201770⟩,
  ⟨4992373,5201111⟩,
  ⟨4991691,5200454⟩,
  ⟨4991011,5199798⟩,
  ⟨4990331,5199143⟩,
  ⟨4989653,5198489⟩,
  ⟨4988976,5197836⟩,
  ⟨4988299,5197184⟩,
  ⟨4987624,5196533⟩,
  ⟨4986950,5195883⟩,
  ⟨4986277,5195235⟩,
  ⟨4985606,5194587⟩
]

theorem screenB531900Block00544_00576 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00544 screenB531900Boundary00576 screenB531900Rows00544_00576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 544 screenB531900Rows00544_00576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows00576_00608 : List CellEndpoint := [
  ⟨4984935,5193940⟩,
  ⟨4984265,5193295⟩,
  ⟨4983597,5192650⟩,
  ⟨4982929,5192007⟩,
  ⟨4982263,5191364⟩,
  ⟨4981597,5190723⟩,
  ⟨4980933,5190083⟩,
  ⟨4980270,5189443⟩,
  ⟨4979608,5188805⟩,
  ⟨4978946,5188168⟩,
  ⟨4978286,5187531⟩,
  ⟨4977627,5186896⟩,
  ⟨4976969,5186262⟩,
  ⟨4976312,5185629⟩,
  ⟨4975656,5184996⟩,
  ⟨4975001,5184365⟩,
  ⟨4974347,5183735⟩,
  ⟨4973694,5183105⟩,
  ⟨4973043,5182477⟩,
  ⟨4972392,5181850⟩,
  ⟨4971742,5181224⟩,
  ⟨4971093,5180598⟩,
  ⟨4970445,5179974⟩,
  ⟨4969798,5179350⟩,
  ⟨4969152,5178728⟩,
  ⟨4968508,5178107⟩,
  ⟨4967864,5177486⟩,
  ⟨4967221,5176867⟩,
  ⟨4966579,5176248⟩,
  ⟨4965938,5175630⟩,
  ⟨4965298,5175014⟩,
  ⟨4964659,5174398⟩
]

theorem screenB531900Block00576_00608 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00576 screenB531900Boundary00608 screenB531900Rows00576_00608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 576 screenB531900Rows00576_00608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows00608_00640 : List CellEndpoint := [
  ⟨4964021,5173783⟩,
  ⟨4963384,5173169⟩,
  ⟨4962748,5172556⟩,
  ⟨4962113,5171944⟩,
  ⟨4961479,5171333⟩,
  ⟨4960846,5170723⟩,
  ⟨4960214,5170114⟩,
  ⟨4959583,5169506⟩,
  ⟨4958952,5168899⟩,
  ⟨4958323,5168292⟩,
  ⟨4957695,5167687⟩,
  ⟨4957067,5167082⟩,
  ⟨4956441,5166478⟩,
  ⟨4955815,5165876⟩,
  ⟨4955190,5165274⟩,
  ⟨4954567,5164673⟩,
  ⟨4953944,5164073⟩,
  ⟨4953322,5163474⟩,
  ⟨4952701,5162875⟩,
  ⟨4952081,5162278⟩,
  ⟨4951462,5161681⟩,
  ⟨4950844,5161086⟩,
  ⟨4950227,5160491⟩,
  ⟨4949610,5159897⟩,
  ⟨4948995,5159304⟩,
  ⟨4948380,5158712⟩,
  ⟨4947766,5158121⟩,
  ⟨4947154,5157531⟩,
  ⟨4946542,5156941⟩,
  ⟨4945931,5156353⟩,
  ⟨4945321,5155765⟩,
  ⟨4944711,5155178⟩
]

theorem screenB531900Block00608_00640 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00608 screenB531900Boundary00640 screenB531900Rows00608_00640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 608 screenB531900Rows00608_00640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows00640_00672 : List CellEndpoint := [
  ⟨4944103,5154592⟩,
  ⟨4943495,5154007⟩,
  ⟨4942889,5153422⟩,
  ⟨4942283,5152839⟩,
  ⟨4941678,5152256⟩,
  ⟨4941074,5151674⟩,
  ⟨4940471,5151093⟩,
  ⟨4939869,5150513⟩,
  ⟨4939267,5149934⟩,
  ⟨4938667,5149355⟩,
  ⟨4938067,5148778⟩,
  ⟨4937468,5148201⟩,
  ⟨4936870,5147625⟩,
  ⟨4936273,5147050⟩,
  ⟨4935677,5146475⟩,
  ⟨4935082,5145902⟩,
  ⟨4934487,5145329⟩,
  ⟨4933893,5144757⟩,
  ⟨4933300,5144186⟩,
  ⟨4932708,5143616⟩,
  ⟨4932117,5143046⟩,
  ⟨4931526,5142478⟩,
  ⟨4930937,5141910⟩,
  ⟨4930348,5141343⟩,
  ⟨4929760,5140777⟩,
  ⟨4929173,5140211⟩,
  ⟨4928586,5139646⟩,
  ⟨4928001,5139082⟩,
  ⟨4927416,5138519⟩,
  ⟨4926832,5137957⟩,
  ⟨4926249,5137395⟩,
  ⟨4925667,5136835⟩
]

theorem screenB531900Block00640_00672 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00640 screenB531900Boundary00672 screenB531900Rows00640_00672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 640 screenB531900Rows00640_00672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows00672_00704 : List CellEndpoint := [
  ⟨4925085,5136275⟩,
  ⟨4924505,5135716⟩,
  ⟨4923925,5135157⟩,
  ⟨4923346,5134599⟩,
  ⟨4922767,5134043⟩,
  ⟨4922190,5133486⟩,
  ⟨4921613,5132931⟩,
  ⟨4921037,5132376⟩,
  ⟨4920462,5131823⟩,
  ⟨4919888,5131269⟩,
  ⟨4919314,5130717⟩,
  ⟨4918741,5130166⟩,
  ⟨4918169,5129615⟩,
  ⟨4917598,5129065⟩,
  ⟨4917027,5128515⟩,
  ⟨4916458,5127967⟩,
  ⟨4915889,5127419⟩,
  ⟨4915320,5126872⟩,
  ⟨4914753,5126325⟩,
  ⟨4914186,5125780⟩,
  ⟨4913620,5125235⟩,
  ⟨4913055,5124691⟩,
  ⟨4912491,5124147⟩,
  ⟨4911927,5123605⟩,
  ⟨4911364,5123063⟩,
  ⟨4910802,5122521⟩,
  ⟨4910241,5121981⟩,
  ⟨4909680,5121441⟩,
  ⟨4909120,5120902⟩,
  ⟨4908561,5120364⟩,
  ⟨4908002,5119826⟩,
  ⟨4907445,5119289⟩
]

theorem screenB531900Block00672_00704 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00672 screenB531900Boundary00704 screenB531900Rows00672_00704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 672 screenB531900Rows00672_00704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows00704_00736 : List CellEndpoint := [
  ⟨4906888,5118753⟩,
  ⟨4906331,5118217⟩,
  ⟨4905776,5117683⟩,
  ⟨4905221,5117148⟩,
  ⟨4904667,5116615⟩,
  ⟨4904114,5116082⟩,
  ⟨4903561,5115550⟩,
  ⟨4903009,5115019⟩,
  ⟨4902458,5114488⟩,
  ⟨4901907,5113958⟩,
  ⟨4901357,5113429⟩,
  ⟨4900808,5112901⟩,
  ⟨4900260,5112373⟩,
  ⟨4899712,5111846⟩,
  ⟨4899165,5111319⟩,
  ⟨4898619,5110793⟩,
  ⟨4898074,5110268⟩,
  ⟨4897529,5109744⟩,
  ⟨4896985,5109220⟩,
  ⟨4896441,5108697⟩,
  ⟨4895898,5108175⟩,
  ⟨4895356,5107653⟩,
  ⟨4894815,5107132⟩,
  ⟨4894274,5106611⟩,
  ⟨4893734,5106092⟩,
  ⟨4893195,5105573⟩,
  ⟨4892656,5105054⟩,
  ⟨4892118,5104536⟩,
  ⟨4891581,5104019⟩,
  ⟨4891045,5103503⟩,
  ⟨4890509,5102987⟩,
  ⟨4889973,5102472⟩
]

theorem screenB531900Block00704_00736 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00704 screenB531900Boundary00736 screenB531900Rows00704_00736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 704 screenB531900Rows00704_00736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows00736_00768 : List CellEndpoint := [
  ⟨4889439,5101957⟩,
  ⟨4888905,5101444⟩,
  ⟨4888372,5100930⟩,
  ⟨4887839,5100418⟩,
  ⟨4887307,5099906⟩,
  ⟨4886776,5099395⟩,
  ⟨4886245,5098884⟩,
  ⟨4885716,5098374⟩,
  ⟨4885186,5097865⟩,
  ⟨4884658,5097356⟩,
  ⟨4884130,5096848⟩,
  ⟨4883602,5096341⟩,
  ⟨4883076,5095834⟩,
  ⟨4882550,5095328⟩,
  ⟨4882025,5094822⟩,
  ⟨4881500,5094317⟩,
  ⟨4880976,5093813⟩,
  ⟨4880452,5093309⟩,
  ⟨4879930,5092806⟩,
  ⟨4879407,5092304⟩,
  ⟨4878886,5091802⟩,
  ⟨4878365,5091301⟩,
  ⟨4877845,5090800⟩,
  ⟨4877325,5090300⟩,
  ⟨4876806,5089801⟩,
  ⟨4876288,5089302⟩,
  ⟨4875770,5088804⟩,
  ⟨4875253,5088307⟩,
  ⟨4874737,5087810⟩,
  ⟨4874221,5087314⟩,
  ⟨4873706,5086818⟩,
  ⟨4873191,5086323⟩
]

theorem screenB531900Block00736_00768 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00736 screenB531900Boundary00768 screenB531900Rows00736_00768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 736 screenB531900Rows00736_00768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows00768_00800 : List CellEndpoint := [
  ⟨4872677,5085828⟩,
  ⟨4872164,5085334⟩,
  ⟨4871651,5084841⟩,
  ⟨4871139,5084348⟩,
  ⟨4870628,5083856⟩,
  ⟨4870117,5083365⟩,
  ⟨4869607,5082874⟩,
  ⟨4869097,5082384⟩,
  ⟨4868588,5081894⟩,
  ⟨4868079,5081405⟩,
  ⟨4867572,5080916⟩,
  ⟨4867064,5080428⟩,
  ⟨4866558,5079941⟩,
  ⟨4866052,5079454⟩,
  ⟨4865546,5078968⟩,
  ⟨4865041,5078482⟩,
  ⟨4864537,5077997⟩,
  ⟨4864034,5077512⟩,
  ⟨4863530,5077028⟩,
  ⟨4863028,5076545⟩,
  ⟨4862526,5076062⟩,
  ⟨4862025,5075580⟩,
  ⟨4861524,5075098⟩,
  ⟨4861024,5074617⟩,
  ⟨4860524,5074137⟩,
  ⟨4860025,5073657⟩,
  ⟨4859527,5073177⟩,
  ⟨4859029,5072699⟩,
  ⟨4858532,5072220⟩,
  ⟨4858035,5071743⟩,
  ⟨4857539,5071265⟩,
  ⟨4857044,5070789⟩
]

theorem screenB531900Block00768_00800 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00768 screenB531900Boundary00800 screenB531900Rows00768_00800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 768 screenB531900Rows00768_00800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows00800_00832 : List CellEndpoint := [
  ⟨4856549,5070313⟩,
  ⟨4856055,5069837⟩,
  ⟨4855561,5069362⟩,
  ⟨4855068,5068888⟩,
  ⟨4854575,5068414⟩,
  ⟨4854083,5067941⟩,
  ⟨4853591,5067468⟩,
  ⟨4853100,5066996⟩,
  ⟨4852610,5066524⟩,
  ⟨4852120,5066053⟩,
  ⟨4851631,5065582⟩,
  ⟨4851142,5065112⟩,
  ⟨4850654,5064643⟩,
  ⟨4850166,5064174⟩,
  ⟨4849679,5063705⟩,
  ⟨4849193,5063237⟩,
  ⟨4848707,5062770⟩,
  ⟨4848221,5062303⟩,
  ⟨4847737,5061837⟩,
  ⟨4847252,5061371⟩,
  ⟨4846768,5060906⟩,
  ⟨4846285,5060441⟩,
  ⟨4845803,5059977⟩,
  ⟨4845320,5059513⟩,
  ⟨4844839,5059050⟩,
  ⟨4844358,5058588⟩,
  ⟨4843877,5058126⟩,
  ⟨4843397,5057664⟩,
  ⟨4842918,5057203⟩,
  ⟨4842439,5056742⟩,
  ⟨4841960,5056282⟩,
  ⟨4841483,5055823⟩
]

theorem screenB531900Block00800_00832 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00800 screenB531900Boundary00832 screenB531900Rows00800_00832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 800 screenB531900Rows00800_00832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows00832_00864 : List CellEndpoint := [
  ⟨4841005,5055364⟩,
  ⟨4840528,5054905⟩,
  ⟨4840052,5054447⟩,
  ⟨4839576,5053990⟩,
  ⟨4839101,5053533⟩,
  ⟨4838627,5053076⟩,
  ⟨4838152,5052621⟩,
  ⟨4837679,5052165⟩,
  ⟨4837206,5051710⟩,
  ⟨4836733,5051256⟩,
  ⟨4836261,5050802⟩,
  ⟨4835789,5050348⟩,
  ⟨4835318,5049895⟩,
  ⟨4834848,5049443⟩,
  ⟨4834378,5048991⟩,
  ⟨4833908,5048540⟩,
  ⟨4833439,5048089⟩,
  ⟨4832971,5047638⟩,
  ⟨4832503,5047188⟩,
  ⟨4832035,5046739⟩,
  ⟨4831568,5046290⟩,
  ⟨4831102,5045841⟩,
  ⟨4830636,5045393⟩,
  ⟨4830170,5044946⟩,
  ⟨4829705,5044499⟩,
  ⟨4829241,5044052⟩,
  ⟨4828777,5043606⟩,
  ⟨4828314,5043161⟩,
  ⟨4827851,5042716⟩,
  ⟨4827388,5042271⟩,
  ⟨4826926,5041827⟩,
  ⟨4826465,5041383⟩
]

theorem screenB531900Block00832_00864 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00832 screenB531900Boundary00864 screenB531900Rows00832_00864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 832 screenB531900Rows00832_00864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows00864_00896 : List CellEndpoint := [
  ⟨4826004,5040940⟩,
  ⟨4825543,5040497⟩,
  ⟨4825083,5040055⟩,
  ⟨4824624,5039613⟩,
  ⟨4824165,5039172⟩,
  ⟨4823706,5038731⟩,
  ⟨4823248,5038291⟩,
  ⟨4822791,5037851⟩,
  ⟨4822334,5037412⟩,
  ⟨4821877,5036973⟩,
  ⟨4821421,5036534⟩,
  ⟨4820965,5036096⟩,
  ⟨4820510,5035659⟩,
  ⟨4820055,5035222⟩,
  ⟨4819601,5034785⟩,
  ⟨4819147,5034349⟩,
  ⟨4818694,5033913⟩,
  ⟨4818241,5033478⟩,
  ⟨4817789,5033043⟩,
  ⟨4817337,5032609⟩,
  ⟨4816886,5032175⟩,
  ⟨4816435,5031742⟩,
  ⟨4815985,5031309⟩,
  ⟨4815535,5030877⟩,
  ⟨4815085,5030444⟩,
  ⟨4814636,5030013⟩,
  ⟨4814188,5029582⟩,
  ⟨4813740,5029151⟩,
  ⟨4813292,5028721⟩,
  ⟨4812845,5028291⟩,
  ⟨4812398,5027862⟩,
  ⟨4811952,5027433⟩
]

theorem screenB531900Block00864_00896 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00864 screenB531900Boundary00896 screenB531900Rows00864_00896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 864 screenB531900Rows00864_00896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows00896_00928 : List CellEndpoint := [
  ⟨4811506,5027004⟩,
  ⟨4811061,5026576⟩,
  ⟨4810616,5026149⟩,
  ⟨4810172,5025722⟩,
  ⟨4809728,5025295⟩,
  ⟨4809284,5024869⟩,
  ⟨4808841,5024443⟩,
  ⟨4808399,5024018⟩,
  ⟨4807956,5023593⟩,
  ⟨4807515,5023168⟩,
  ⟨4807074,5022744⟩,
  ⟨4806633,5022321⟩,
  ⟨4806192,5021898⟩,
  ⟨4805753,5021475⟩,
  ⟨4805313,5021052⟩,
  ⟨4804874,5020631⟩,
  ⟨4804436,5020209⟩,
  ⟨4803997,5019788⟩,
  ⟨4803560,5019368⟩,
  ⟨4803123,5018947⟩,
  ⟨4802686,5018528⟩,
  ⟨4802249,5018108⟩,
  ⟨4801814,5017689⟩,
  ⟨4801378,5017271⟩,
  ⟨4800943,5016853⟩,
  ⟨4800508,5016435⟩,
  ⟨4800074,5016018⟩,
  ⟨4799641,5015601⟩,
  ⟨4799207,5015185⟩,
  ⟨4798774,5014769⟩,
  ⟨4798342,5014353⟩,
  ⟨4797910,5013938⟩
]

theorem screenB531900Block00896_00928 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00896 screenB531900Boundary00928 screenB531900Rows00896_00928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 896 screenB531900Rows00896_00928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows00928_00960 : List CellEndpoint := [
  ⟨4797478,5013524⟩,
  ⟨4797047,5013109⟩,
  ⟨4796616,5012695⟩,
  ⟨4796186,5012282⟩,
  ⟨4795756,5011869⟩,
  ⟨4795327,5011456⟩,
  ⟨4794898,5011044⟩,
  ⟨4794469,5010632⟩,
  ⟨4794041,5010221⟩,
  ⟨4793613,5009810⟩,
  ⟨4793186,5009399⟩,
  ⟨4792759,5008989⟩,
  ⟨4792333,5008579⟩,
  ⟨4791907,5008170⟩,
  ⟨4791481,5007761⟩,
  ⟨4791056,5007352⟩,
  ⟨4790631,5006944⟩,
  ⟨4790206,5006537⟩,
  ⟨4789782,5006129⟩,
  ⟨4789359,5005722⟩,
  ⟨4788936,5005316⟩,
  ⟨4788513,5004909⟩,
  ⟨4788090,5004504⟩,
  ⟨4787669,5004098⟩,
  ⟨4787247,5003693⟩,
  ⟨4786826,5003289⟩,
  ⟨4786405,5002885⟩,
  ⟨4785985,5002481⟩,
  ⟨4785565,5002077⟩,
  ⟨4785145,5001674⟩,
  ⟨4784726,5001272⟩,
  ⟨4784308,5000870⟩
]

theorem screenB531900Block00928_00960 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00928 screenB531900Boundary00960 screenB531900Rows00928_00960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 928 screenB531900Rows00928_00960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows00960_00992 : List CellEndpoint := [
  ⟨4783889,5000468⟩,
  ⟨4783471,5000066⟩,
  ⟨4783054,4999665⟩,
  ⟨4782637,4999264⟩,
  ⟨4782220,4998864⟩,
  ⟨4781804,4998464⟩,
  ⟨4781388,4998065⟩,
  ⟨4780972,4997666⟩,
  ⟨4780557,4997267⟩,
  ⟨4780143,4996868⟩,
  ⟨4779728,4996470⟩,
  ⟨4779314,4996073⟩,
  ⟨4778901,4995676⟩,
  ⟨4778488,4995279⟩,
  ⟨4778075,4994882⟩,
  ⟨4777663,4994486⟩,
  ⟨4777251,4994090⟩,
  ⟨4776839,4993695⟩,
  ⟨4776428,4993300⟩,
  ⟨4776017,4992906⟩,
  ⟨4775607,4992511⟩,
  ⟨4775197,4992117⟩,
  ⟨4774787,4991724⟩,
  ⟨4774378,4991331⟩,
  ⟨4773969,4990938⟩,
  ⟨4773560,4990546⟩,
  ⟨4773152,4990154⟩,
  ⟨4772744,4989762⟩,
  ⟨4772337,4989371⟩,
  ⟨4771930,4988980⟩,
  ⟨4771523,4988589⟩,
  ⟨4771117,4988199⟩
]

theorem screenB531900Block00960_00992 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00960 screenB531900Boundary00992 screenB531900Rows00960_00992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 960 screenB531900Rows00960_00992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows00992_01024 : List CellEndpoint := [
  ⟨4770711,4987810⟩,
  ⟨4770306,4987420⟩,
  ⟨4769901,4987031⟩,
  ⟨4769496,4986642⟩,
  ⟨4769092,4986254⟩,
  ⟨4768688,4985866⟩,
  ⟨4768284,4985478⟩,
  ⟨4767881,4985091⟩,
  ⟨4767478,4984704⟩,
  ⟨4767076,4984318⟩,
  ⟨4766673,4983932⟩,
  ⟨4766272,4983546⟩,
  ⟨4765870,4983160⟩,
  ⟨4765469,4982775⟩,
  ⟨4765069,4982390⟩,
  ⟨4764668,4982006⟩,
  ⟨4764269,4981622⟩,
  ⟨4763869,4981238⟩,
  ⟨4763470,4980855⟩,
  ⟨4763071,4980472⟩,
  ⟨4762673,4980089⟩,
  ⟨4762274,4979707⟩,
  ⟨4761877,4979325⟩,
  ⟨4761479,4978943⟩,
  ⟨4761082,4978562⟩,
  ⟨4760686,4978181⟩,
  ⟨4760289,4977801⟩,
  ⟨4759893,4977421⟩,
  ⟨4759498,4977041⟩,
  ⟨4759103,4976661⟩,
  ⟨4758708,4976282⟩,
  ⟨4758313,4975903⟩
]

theorem screenB531900Block00992_01024 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00992 screenB531900Boundary01024 screenB531900Rows00992_01024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 992 screenB531900Rows00992_01024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows00000_00064 : List CellEndpoint := screenB531900Rows00000_00032++screenB531900Rows00032_00064
theorem screenB531900Block00000_00064 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00000 screenB531900Boundary00064 screenB531900Rows00000_00064 :=
  screenB531900Block00000_00032.append screenB531900Block00032_00064

def screenB531900Rows00064_00128 : List CellEndpoint := screenB531900Rows00064_00096++screenB531900Rows00096_00128
theorem screenB531900Block00064_00128 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00064 screenB531900Boundary00128 screenB531900Rows00064_00128 :=
  screenB531900Block00064_00096.append screenB531900Block00096_00128

def screenB531900Rows00000_00128 : List CellEndpoint := screenB531900Rows00000_00064++screenB531900Rows00064_00128
theorem screenB531900Block00000_00128 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00000 screenB531900Boundary00128 screenB531900Rows00000_00128 :=
  screenB531900Block00000_00064.append screenB531900Block00064_00128

def screenB531900Rows00128_00192 : List CellEndpoint := screenB531900Rows00128_00160++screenB531900Rows00160_00192
theorem screenB531900Block00128_00192 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00128 screenB531900Boundary00192 screenB531900Rows00128_00192 :=
  screenB531900Block00128_00160.append screenB531900Block00160_00192

def screenB531900Rows00192_00256 : List CellEndpoint := screenB531900Rows00192_00224++screenB531900Rows00224_00256
theorem screenB531900Block00192_00256 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00192 screenB531900Boundary00256 screenB531900Rows00192_00256 :=
  screenB531900Block00192_00224.append screenB531900Block00224_00256

def screenB531900Rows00128_00256 : List CellEndpoint := screenB531900Rows00128_00192++screenB531900Rows00192_00256
theorem screenB531900Block00128_00256 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00128 screenB531900Boundary00256 screenB531900Rows00128_00256 :=
  screenB531900Block00128_00192.append screenB531900Block00192_00256

def screenB531900Rows00000_00256 : List CellEndpoint := screenB531900Rows00000_00128++screenB531900Rows00128_00256
theorem screenB531900Block00000_00256 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00000 screenB531900Boundary00256 screenB531900Rows00000_00256 :=
  screenB531900Block00000_00128.append screenB531900Block00128_00256

def screenB531900Rows00256_00320 : List CellEndpoint := screenB531900Rows00256_00288++screenB531900Rows00288_00320
theorem screenB531900Block00256_00320 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00256 screenB531900Boundary00320 screenB531900Rows00256_00320 :=
  screenB531900Block00256_00288.append screenB531900Block00288_00320

def screenB531900Rows00320_00384 : List CellEndpoint := screenB531900Rows00320_00352++screenB531900Rows00352_00384
theorem screenB531900Block00320_00384 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00320 screenB531900Boundary00384 screenB531900Rows00320_00384 :=
  screenB531900Block00320_00352.append screenB531900Block00352_00384

def screenB531900Rows00256_00384 : List CellEndpoint := screenB531900Rows00256_00320++screenB531900Rows00320_00384
theorem screenB531900Block00256_00384 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00256 screenB531900Boundary00384 screenB531900Rows00256_00384 :=
  screenB531900Block00256_00320.append screenB531900Block00320_00384

def screenB531900Rows00384_00448 : List CellEndpoint := screenB531900Rows00384_00416++screenB531900Rows00416_00448
theorem screenB531900Block00384_00448 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00384 screenB531900Boundary00448 screenB531900Rows00384_00448 :=
  screenB531900Block00384_00416.append screenB531900Block00416_00448

def screenB531900Rows00448_00512 : List CellEndpoint := screenB531900Rows00448_00480++screenB531900Rows00480_00512
theorem screenB531900Block00448_00512 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00448 screenB531900Boundary00512 screenB531900Rows00448_00512 :=
  screenB531900Block00448_00480.append screenB531900Block00480_00512

def screenB531900Rows00384_00512 : List CellEndpoint := screenB531900Rows00384_00448++screenB531900Rows00448_00512
theorem screenB531900Block00384_00512 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00384 screenB531900Boundary00512 screenB531900Rows00384_00512 :=
  screenB531900Block00384_00448.append screenB531900Block00448_00512

def screenB531900Rows00256_00512 : List CellEndpoint := screenB531900Rows00256_00384++screenB531900Rows00384_00512
theorem screenB531900Block00256_00512 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00256 screenB531900Boundary00512 screenB531900Rows00256_00512 :=
  screenB531900Block00256_00384.append screenB531900Block00384_00512

def screenB531900Rows00000_00512 : List CellEndpoint := screenB531900Rows00000_00256++screenB531900Rows00256_00512
theorem screenB531900Block00000_00512 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00000 screenB531900Boundary00512 screenB531900Rows00000_00512 :=
  screenB531900Block00000_00256.append screenB531900Block00256_00512

def screenB531900Rows00512_00576 : List CellEndpoint := screenB531900Rows00512_00544++screenB531900Rows00544_00576
theorem screenB531900Block00512_00576 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00512 screenB531900Boundary00576 screenB531900Rows00512_00576 :=
  screenB531900Block00512_00544.append screenB531900Block00544_00576

def screenB531900Rows00576_00640 : List CellEndpoint := screenB531900Rows00576_00608++screenB531900Rows00608_00640
theorem screenB531900Block00576_00640 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00576 screenB531900Boundary00640 screenB531900Rows00576_00640 :=
  screenB531900Block00576_00608.append screenB531900Block00608_00640

def screenB531900Rows00512_00640 : List CellEndpoint := screenB531900Rows00512_00576++screenB531900Rows00576_00640
theorem screenB531900Block00512_00640 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00512 screenB531900Boundary00640 screenB531900Rows00512_00640 :=
  screenB531900Block00512_00576.append screenB531900Block00576_00640

def screenB531900Rows00640_00704 : List CellEndpoint := screenB531900Rows00640_00672++screenB531900Rows00672_00704
theorem screenB531900Block00640_00704 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00640 screenB531900Boundary00704 screenB531900Rows00640_00704 :=
  screenB531900Block00640_00672.append screenB531900Block00672_00704

def screenB531900Rows00704_00768 : List CellEndpoint := screenB531900Rows00704_00736++screenB531900Rows00736_00768
theorem screenB531900Block00704_00768 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00704 screenB531900Boundary00768 screenB531900Rows00704_00768 :=
  screenB531900Block00704_00736.append screenB531900Block00736_00768

def screenB531900Rows00640_00768 : List CellEndpoint := screenB531900Rows00640_00704++screenB531900Rows00704_00768
theorem screenB531900Block00640_00768 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00640 screenB531900Boundary00768 screenB531900Rows00640_00768 :=
  screenB531900Block00640_00704.append screenB531900Block00704_00768

def screenB531900Rows00512_00768 : List CellEndpoint := screenB531900Rows00512_00640++screenB531900Rows00640_00768
theorem screenB531900Block00512_00768 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00512 screenB531900Boundary00768 screenB531900Rows00512_00768 :=
  screenB531900Block00512_00640.append screenB531900Block00640_00768

def screenB531900Rows00768_00832 : List CellEndpoint := screenB531900Rows00768_00800++screenB531900Rows00800_00832
theorem screenB531900Block00768_00832 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00768 screenB531900Boundary00832 screenB531900Rows00768_00832 :=
  screenB531900Block00768_00800.append screenB531900Block00800_00832

def screenB531900Rows00832_00896 : List CellEndpoint := screenB531900Rows00832_00864++screenB531900Rows00864_00896
theorem screenB531900Block00832_00896 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00832 screenB531900Boundary00896 screenB531900Rows00832_00896 :=
  screenB531900Block00832_00864.append screenB531900Block00864_00896

def screenB531900Rows00768_00896 : List CellEndpoint := screenB531900Rows00768_00832++screenB531900Rows00832_00896
theorem screenB531900Block00768_00896 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00768 screenB531900Boundary00896 screenB531900Rows00768_00896 :=
  screenB531900Block00768_00832.append screenB531900Block00832_00896

def screenB531900Rows00896_00960 : List CellEndpoint := screenB531900Rows00896_00928++screenB531900Rows00928_00960
theorem screenB531900Block00896_00960 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00896 screenB531900Boundary00960 screenB531900Rows00896_00960 :=
  screenB531900Block00896_00928.append screenB531900Block00928_00960

def screenB531900Rows00960_01024 : List CellEndpoint := screenB531900Rows00960_00992++screenB531900Rows00992_01024
theorem screenB531900Block00960_01024 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00960 screenB531900Boundary01024 screenB531900Rows00960_01024 :=
  screenB531900Block00960_00992.append screenB531900Block00992_01024

def screenB531900Rows00896_01024 : List CellEndpoint := screenB531900Rows00896_00960++screenB531900Rows00960_01024
theorem screenB531900Block00896_01024 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00896 screenB531900Boundary01024 screenB531900Rows00896_01024 :=
  screenB531900Block00896_00960.append screenB531900Block00960_01024

def screenB531900Rows00768_01024 : List CellEndpoint := screenB531900Rows00768_00896++screenB531900Rows00896_01024
theorem screenB531900Block00768_01024 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00768 screenB531900Boundary01024 screenB531900Rows00768_01024 :=
  screenB531900Block00768_00896.append screenB531900Block00896_01024

def screenB531900Rows00512_01024 : List CellEndpoint := screenB531900Rows00512_00768++screenB531900Rows00768_01024
theorem screenB531900Block00512_01024 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00512 screenB531900Boundary01024 screenB531900Rows00512_01024 :=
  screenB531900Block00512_00768.append screenB531900Block00768_01024

def screenB531900Rows00000_01024 : List CellEndpoint := screenB531900Rows00000_00512++screenB531900Rows00512_01024
theorem screenB531900Block00000_01024 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00000 screenB531900Boundary01024 screenB531900Rows00000_01024 :=
  screenB531900Block00000_00512.append screenB531900Block00512_01024

end V8.RealModel.ScreenGrid
