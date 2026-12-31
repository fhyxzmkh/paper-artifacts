import V8Math.ScreenA175400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA175400Rows00000_00032 : List CellEndpoint := [
  ⟨6878615,8000000⟩,
  ⟨6678288,7033475⟩,
  ⟨6558385,6837511⟩,
  ⟨6472023,6720335⟩,
  ⟨6404267,6635994⟩,
  ⟨6348394,6569859⟩,
  ⟨6300785,6515345⟩,
  ⟨6259264,6468911⟩,
  ⟨6222421,6428429⟩,
  ⟨6189286,6392518⟩,
  ⟨6159166,6360230⟩,
  ⟨6131545,6330886⟩,
  ⟨6106032,6303984⟩,
  ⟨6082319,6279138⟩,
  ⟨6060163,6256052⟩,
  ⟨6039368,6234485⟩,
  ⟨6019772,6214246⟩,
  ⟨6001240,6195177⟩,
  ⟨5983660,6177146⟩,
  ⟨5966937,6160045⟩,
  ⟨5950988,6143779⟩,
  ⟨5935744,6128269⟩,
  ⟨5921143,6113445⟩,
  ⟨5907130,6099249⟩,
  ⟨5893661,6085627⟩,
  ⟨5880692,6072534⟩,
  ⟨5868187,6059929⟩,
  ⟨5856113,6047776⟩,
  ⟨5844440,6036044⟩,
  ⟨5833141,6024702⟩,
  ⟨5822194,6013726⟩,
  ⟨5811575,6003091⟩
]

theorem screenA175400Block00000_00032 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00000 screenA175400Boundary00032 screenA175400Rows00000_00032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 0 screenA175400Rows00000_00032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows00032_00064 : List CellEndpoint := [
  ⟨5801266,5992777⟩,
  ⟨5791248,5982765⟩,
  ⟨5781504,5973036⟩,
  ⟨5772021,5963574⟩,
  ⟨5762782,5954366⟩,
  ⟨5753777,5945397⟩,
  ⟨5744993,5936654⟩,
  ⟨5736419,5928127⟩,
  ⟨5728045,5919805⟩,
  ⟨5719861,5911677⟩,
  ⟨5711860,5903735⟩,
  ⟨5704032,5895971⟩,
  ⟨5696370,5888375⟩,
  ⟨5688867,5880941⟩,
  ⟨5681517,5873662⟩,
  ⟨5674312,5866531⟩,
  ⟨5667248,5859542⟩,
  ⟨5660318,5852689⟩,
  ⟨5653518,5845968⟩,
  ⟨5646842,5839373⟩,
  ⟨5640286,5832898⟩,
  ⟨5633846,5826541⟩,
  ⟨5627517,5820296⟩,
  ⟨5621295,5814159⟩,
  ⟨5615178,5808127⟩,
  ⟨5609160,5802196⟩,
  ⟨5603240,5796363⟩,
  ⟨5597413,5790624⟩,
  ⟨5591677,5784976⟩,
  ⟨5586029,5779416⟩,
  ⟨5580466,5773942⟩,
  ⟨5574986,5768550⟩
]

theorem screenA175400Block00032_00064 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00032 screenA175400Boundary00064 screenA175400Rows00032_00064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 32 screenA175400Rows00032_00064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows00064_00096 : List CellEndpoint := [
  ⟨5569585,5763239⟩,
  ⟨5564262,5758005⟩,
  ⟨5559014,5752847⟩,
  ⟨5553840,5747763⟩,
  ⟨5548737,5742749⟩,
  ⟨5543702,5737805⟩,
  ⟨5538735,5732928⟩,
  ⟨5533834,5728116⟩,
  ⟨5528996,5723368⟩,
  ⟨5524219,5718681⟩,
  ⟨5519504,5714055⟩,
  ⟨5514846,5709487⟩,
  ⟨5510246,5704977⟩,
  ⟨5505702,5700522⟩,
  ⟨5501213,5696121⟩,
  ⟨5496776,5691774⟩,
  ⟨5492391,5687478⟩,
  ⟨5488057,5683232⟩,
  ⟨5483772,5679035⟩,
  ⟨5479535,5674887⟩,
  ⟨5475346,5670785⟩,
  ⟨5471202,5666729⟩,
  ⟨5467104,5662718⟩,
  ⟨5463049,5658750⟩,
  ⟨5459038,5654825⟩,
  ⟨5455068,5650943⟩,
  ⟨5451140,5647101⟩,
  ⟨5447252,5643299⟩,
  ⟨5443404,5639536⟩,
  ⟨5439594,5635811⟩,
  ⟨5435822,5632124⟩,
  ⟨5432087,5628474⟩
]

theorem screenA175400Block00064_00096 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00064 screenA175400Boundary00096 screenA175400Rows00064_00096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 64 screenA175400Rows00064_00096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows00096_00128 : List CellEndpoint := [
  ⟨5428388,5624860⟩,
  ⟨5424725,5621281⟩,
  ⟨5421097,5617737⟩,
  ⟨5417503,5614226⟩,
  ⟨5413943,5610749⟩,
  ⟨5410415,5607305⟩,
  ⟨5406920,5603892⟩,
  ⟨5403457,5600511⟩,
  ⟨5400024,5597161⟩,
  ⟨5396622,5593840⟩,
  ⟨5393250,5590550⟩,
  ⟨5389908,5587288⟩,
  ⟨5386594,5584055⟩,
  ⟨5383309,5580850⟩,
  ⟨5380051,5577673⟩,
  ⟨5376821,5574523⟩,
  ⟨5373618,5571399⟩,
  ⟨5370442,5568301⟩,
  ⟨5367291,5565230⟩,
  ⟨5364166,5562183⟩,
  ⟨5361066,5559161⟩,
  ⟨5357991,5556164⟩,
  ⟨5354940,5553190⟩,
  ⟨5351913,5550241⟩,
  ⟨5348909,5547314⟩,
  ⟨5345929,5544410⟩,
  ⟨5342971,5541529⟩,
  ⟨5340036,5538670⟩,
  ⟨5337123,5535833⟩,
  ⟨5334232,5533017⟩,
  ⟨5331362,5530222⟩,
  ⟨5328513,5527448⟩
]

theorem screenA175400Block00096_00128 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00096 screenA175400Boundary00128 screenA175400Rows00096_00128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 96 screenA175400Rows00096_00128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows00128_00160 : List CellEndpoint := [
  ⟨5325685,5524694⟩,
  ⟨5322877,5521961⟩,
  ⟨5320090,5519247⟩,
  ⟨5317322,5516553⟩,
  ⟨5314574,5513879⟩,
  ⟨5311845,5511223⟩,
  ⟨5309135,5508586⟩,
  ⟨5306444,5505967⟩,
  ⟨5303771,5503367⟩,
  ⟨5301117,5500784⟩,
  ⟨5298480,5498219⟩,
  ⟨5295861,5495672⟩,
  ⟨5293260,5493141⟩,
  ⟨5290676,5490628⟩,
  ⟨5288108,5488131⟩,
  ⟨5285558,5485651⟩,
  ⟨5283024,5483187⟩,
  ⟨5280506,5480739⟩,
  ⟨5278004,5478306⟩,
  ⟨5275518,5475890⟩,
  ⟨5273048,5473489⟩,
  ⟨5270593,5471102⟩,
  ⟨5268154,5468731⟩,
  ⟨5265729,5466375⟩,
  ⟨5263320,5464033⟩,
  ⟨5260925,5461706⟩,
  ⟨5258544,5459393⟩,
  ⟨5256178,5457094⟩,
  ⟨5253826,5454809⟩,
  ⟨5251488,5452538⟩,
  ⟨5249164,5450280⟩,
  ⟨5246853,5448035⟩
]

theorem screenA175400Block00128_00160 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00128 screenA175400Boundary00160 screenA175400Rows00128_00160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 128 screenA175400Rows00128_00160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows00160_00192 : List CellEndpoint := [
  ⟨5244556,5445804⟩,
  ⟨5242272,5443586⟩,
  ⟨5240002,5441381⟩,
  ⟨5237744,5439188⟩,
  ⟨5235499,5437008⟩,
  ⟨5233266,5434841⟩,
  ⟨5231047,5432685⟩,
  ⟨5228839,5430542⟩,
  ⟨5226644,5428411⟩,
  ⟨5224461,5426292⟩,
  ⟨5222290,5424184⟩,
  ⟨5220131,5422088⟩,
  ⟨5217983,5420004⟩,
  ⟨5215847,5417931⟩,
  ⟨5213722,5415869⟩,
  ⟨5211609,5413818⟩,
  ⟨5209507,5411778⟩,
  ⟨5207416,5409749⟩,
  ⟨5205336,5407731⟩,
  ⟨5203266,5405723⟩,
  ⟨5201208,5403726⟩,
  ⟨5199159,5401739⟩,
  ⟨5197122,5399763⟩,
  ⟨5195095,5397796⟩,
  ⟨5193078,5395840⟩,
  ⟨5191071,5393893⟩,
  ⟨5189074,5391957⟩,
  ⟨5187087,5390030⟩,
  ⟨5185110,5388113⟩,
  ⟨5183143,5386205⟩,
  ⟨5181185,5384307⟩,
  ⟨5179237,5382418⟩
]

theorem screenA175400Block00160_00192 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00160 screenA175400Boundary00192 screenA175400Rows00160_00192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 160 screenA175400Rows00160_00192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows00192_00224 : List CellEndpoint := [
  ⟨5177298,5380538⟩,
  ⟨5175369,5378668⟩,
  ⟨5173449,5376806⟩,
  ⟨5171538,5374954⟩,
  ⟨5169636,5373110⟩,
  ⟨5167743,5371275⟩,
  ⟨5165859,5369449⟩,
  ⟨5163984,5367632⟩,
  ⟨5162118,5365823⟩,
  ⟨5160260,5364022⟩,
  ⟨5158411,5362230⟩,
  ⟨5156570,5360446⟩,
  ⟨5154737,5358671⟩,
  ⟨5152913,5356903⟩,
  ⟨5151097,5355144⟩,
  ⟨5149290,5353392⟩,
  ⟨5147490,5351649⟩,
  ⟨5145698,5349913⟩,
  ⟨5143915,5348185⟩,
  ⟨5142139,5346465⟩,
  ⟨5140371,5344752⟩,
  ⟨5138610,5343047⟩,
  ⟨5136858,5341350⟩,
  ⟨5135113,5339659⟩,
  ⟨5133375,5337976⟩,
  ⟨5131645,5336301⟩,
  ⟨5129922,5334632⟩,
  ⟨5128207,5332971⟩,
  ⟨5126498,5331317⟩,
  ⟨5124797,5329670⟩,
  ⟨5123103,5328030⟩,
  ⟨5121417,5326397⟩
]

theorem screenA175400Block00192_00224 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00192 screenA175400Boundary00224 screenA175400Rows00192_00224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 192 screenA175400Rows00192_00224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows00224_00256 : List CellEndpoint := [
  ⟨5119737,5324770⟩,
  ⟨5118064,5323150⟩,
  ⟨5116398,5321538⟩,
  ⟨5114738,5319931⟩,
  ⟨5113086,5318332⟩,
  ⟨5111440,5316739⟩,
  ⟨5109801,5315152⟩,
  ⟨5108169,5313572⟩,
  ⟨5106543,5311998⟩,
  ⟨5104923,5310431⟩,
  ⟨5103310,5308869⟩,
  ⟨5101703,5307314⟩,
  ⟨5100103,5305766⟩,
  ⟨5098509,5304223⟩,
  ⟨5096921,5302687⟩,
  ⟨5095339,5301156⟩,
  ⟨5093764,5299631⟩,
  ⟨5092194,5298113⟩,
  ⟨5090631,5296600⟩,
  ⟨5089073,5295093⟩,
  ⟨5087521,5293592⟩,
  ⟨5085976,5292097⟩,
  ⟨5084436,5290607⟩,
  ⟨5082902,5289123⟩,
  ⟨5081373,5287645⟩,
  ⟨5079851,5286172⟩,
  ⟨5078334,5284705⟩,
  ⟨5076822,5283243⟩,
  ⟨5075317,5281786⟩,
  ⟨5073816,5280335⟩,
  ⟨5072321,5278890⟩,
  ⟨5070832,5277449⟩
]

theorem screenA175400Block00224_00256 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00224 screenA175400Boundary00256 screenA175400Rows00224_00256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 224 screenA175400Rows00224_00256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows00256_00288 : List CellEndpoint := [
  ⟨5069348,5276014⟩,
  ⟨5067869,5274584⟩,
  ⟨5066396,5273160⟩,
  ⟨5064928,5271740⟩,
  ⟨5063465,5270326⟩,
  ⟨5062008,5268916⟩,
  ⟨5060555,5267512⟩,
  ⟨5059108,5266113⟩,
  ⟨5057666,5264718⟩,
  ⟨5056229,5263329⟩,
  ⟨5054797,5261945⟩,
  ⟨5053369,5260565⟩,
  ⟨5051947,5259190⟩,
  ⟨5050530,5257820⟩,
  ⟨5049118,5256455⟩,
  ⟨5047710,5255094⟩,
  ⟨5046307,5253738⟩,
  ⟨5044909,5252387⟩,
  ⟨5043516,5251040⟩,
  ⟨5042127,5249698⟩,
  ⟨5040743,5248361⟩,
  ⟨5039364,5247028⟩,
  ⟨5037989,5245699⟩,
  ⟨5036619,5244375⟩,
  ⟨5035253,5243056⟩,
  ⟨5033892,5241741⟩,
  ⟨5032536,5240430⟩,
  ⟨5031184,5239123⟩,
  ⟨5029836,5237821⟩,
  ⟨5028493,5236523⟩,
  ⟨5027154,5235229⟩,
  ⟨5025819,5233940⟩
]

theorem screenA175400Block00256_00288 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00256 screenA175400Boundary00288 screenA175400Rows00256_00288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 256 screenA175400Rows00256_00288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows00288_00320 : List CellEndpoint := [
  ⟨5024488,5232655⟩,
  ⟨5023162,5231373⟩,
  ⟨5021840,5230097⟩,
  ⟨5020523,5228824⟩,
  ⟨5019209,5227555⟩,
  ⟨5017900,5226290⟩,
  ⟨5016595,5225029⟩,
  ⟨5015294,5223773⟩,
  ⟨5013997,5222520⟩,
  ⟨5012704,5221271⟩,
  ⟨5011415,5220026⟩,
  ⟨5010130,5218785⟩,
  ⟨5008849,5217548⟩,
  ⟨5007572,5216315⟩,
  ⟨5006299,5215085⟩,
  ⟨5005029,5213860⟩,
  ⟨5003764,5212638⟩,
  ⟨5002503,5211419⟩,
  ⟨5001245,5210205⟩,
  ⟨4999991,5208994⟩,
  ⟨4998741,5207787⟩,
  ⟨4997495,5206584⟩,
  ⟨4996252,5205384⟩,
  ⟨4995013,5204188⟩,
  ⟨4993778,5202995⟩,
  ⟨4992546,5201806⟩,
  ⟨4991318,5200621⟩,
  ⟨4990094,5199439⟩,
  ⟨4988873,5198260⟩,
  ⟨4987656,5197085⟩,
  ⟨4986442,5195914⟩,
  ⟨4985232,5194745⟩
]

theorem screenA175400Block00288_00320 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00288 screenA175400Boundary00320 screenA175400Rows00288_00320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 288 screenA175400Rows00288_00320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows00320_00352 : List CellEndpoint := [
  ⟨4984025,5193581⟩,
  ⟨4982822,5192419⟩,
  ⟨4981623,5191261⟩,
  ⟨4980426,5190107⟩,
  ⟨4979233,5188956⟩,
  ⟨4978044,5187808⟩,
  ⟨4976858,5186663⟩,
  ⟨4975675,5185522⟩,
  ⟨4974496,5184383⟩,
  ⟨4973320,5183248⟩,
  ⟨4972147,5182117⟩,
  ⟨4970978,5180988⟩,
  ⟨4969812,5179863⟩,
  ⟨4968649,5178741⟩,
  ⟨4967489,5177622⟩,
  ⟨4966332,5176506⟩,
  ⟨4965179,5175393⟩,
  ⟨4964029,5174283⟩,
  ⟨4962882,5173176⟩,
  ⟨4961738,5172073⟩,
  ⟨4960597,5170972⟩,
  ⟨4959460,5169875⟩,
  ⟨4958325,5168780⟩,
  ⟨4957193,5167688⟩,
  ⟨4956065,5166600⟩,
  ⟨4954940,5165514⟩,
  ⟨4953817,5164431⟩,
  ⟨4952698,5163352⟩,
  ⟨4951581,5162275⟩,
  ⟨4950468,5161200⟩,
  ⟨4949357,5160129⟩,
  ⟨4948249,5159061⟩
]

theorem screenA175400Block00320_00352 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00320 screenA175400Boundary00352 screenA175400Rows00320_00352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 320 screenA175400Rows00320_00352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows00352_00384 : List CellEndpoint := [
  ⟨4947145,5157995⟩,
  ⟨4946043,5156933⟩,
  ⟨4944944,5155873⟩,
  ⟨4943848,5154816⟩,
  ⟨4942755,5153761⟩,
  ⟨4941664,5152710⟩,
  ⟨4940577,5151661⟩,
  ⟨4939492,5150615⟩,
  ⟨4938410,5149571⟩,
  ⟨4937331,5148531⟩,
  ⟨4936254,5147493⟩,
  ⟨4935181,5146457⟩,
  ⟨4934110,5145424⟩,
  ⟨4933041,5144394⟩,
  ⟨4931976,5143367⟩,
  ⟨4930913,5142342⟩,
  ⟨4929853,5141320⟩,
  ⟨4928795,5140300⟩,
  ⟨4927740,5139283⟩,
  ⟨4926688,5138269⟩,
  ⟨4925638,5137257⟩,
  ⟨4924591,5136247⟩,
  ⟨4923547,5135240⟩,
  ⟨4922505,5134236⟩,
  ⟨4921466,5133234⟩,
  ⟨4920429,5132234⟩,
  ⟨4919395,5131237⟩,
  ⟨4918363,5130243⟩,
  ⟨4917334,5129251⟩,
  ⟨4916307,5128261⟩,
  ⟨4915283,5127274⟩,
  ⟨4914261,5126289⟩
]

theorem screenA175400Block00352_00384 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00352 screenA175400Boundary00384 screenA175400Rows00352_00384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 352 screenA175400Rows00352_00384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows00384_00416 : List CellEndpoint := [
  ⟨4913242,5125307⟩,
  ⟨4912225,5124327⟩,
  ⟨4911210,5123349⟩,
  ⟨4910198,5122374⟩,
  ⟨4909189,5121401⟩,
  ⟨4908182,5120430⟩,
  ⟨4907177,5119461⟩,
  ⟨4906174,5118495⟩,
  ⟨4905174,5117532⟩,
  ⟨4904177,5116570⟩,
  ⟨4903181,5115611⟩,
  ⟨4902188,5114654⟩,
  ⟨4901198,5113699⟩,
  ⟨4900209,5112747⟩,
  ⟨4899223,5111797⟩,
  ⟨4898239,5110849⟩,
  ⟨4897258,5109903⟩,
  ⟨4896278,5108960⟩,
  ⟨4895301,5108018⟩,
  ⟨4894327,5107079⟩,
  ⟨4893354,5106142⟩,
  ⟨4892384,5105207⟩,
  ⟨4891416,5104274⟩,
  ⟨4890450,5103344⟩,
  ⟨4889486,5102415⟩,
  ⟨4888524,5101489⟩,
  ⟨4887565,5100565⟩,
  ⟨4886608,5099642⟩,
  ⟨4885653,5098722⟩,
  ⟨4884700,5097804⟩,
  ⟨4883749,5096888⟩,
  ⟨4882800,5095975⟩
]

theorem screenA175400Block00384_00416 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00384 screenA175400Boundary00416 screenA175400Rows00384_00416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 384 screenA175400Rows00384_00416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows00416_00448 : List CellEndpoint := [
  ⟨4881854,5095063⟩,
  ⟨4880909,5094153⟩,
  ⟨4879967,5093245⟩,
  ⟨4879026,5092339⟩,
  ⟨4878088,5091436⟩,
  ⟨4877152,5090534⟩,
  ⟨4876218,5089634⟩,
  ⟨4875285,5088736⟩,
  ⟨4874355,5087841⟩,
  ⟨4873427,5086947⟩,
  ⟨4872501,5086055⟩,
  ⟨4871577,5085165⟩,
  ⟨4870655,5084277⟩,
  ⟨4869735,5083391⟩,
  ⟨4868817,5082507⟩,
  ⟨4867901,5081625⟩,
  ⟨4866987,5080744⟩,
  ⟨4866074,5079866⟩,
  ⟨4865164,5078989⟩,
  ⟨4864256,5078115⟩,
  ⟨4863349,5077242⟩,
  ⟨4862445,5076371⟩,
  ⟨4861542,5075502⟩,
  ⟨4860641,5074635⟩,
  ⟨4859743,5073769⟩,
  ⟨4858846,5072906⟩,
  ⟨4857951,5072044⟩,
  ⟨4857057,5071184⟩,
  ⟨4856166,5070326⟩,
  ⟨4855276,5069469⟩,
  ⟨4854389,5068615⟩,
  ⟨4853503,5067762⟩
]

theorem screenA175400Block00416_00448 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00416 screenA175400Boundary00448 screenA175400Rows00416_00448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 416 screenA175400Rows00416_00448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows00448_00480 : List CellEndpoint := [
  ⟨4852619,5066911⟩,
  ⟨4851737,5066062⟩,
  ⟨4850856,5065214⟩,
  ⟨4849978,5064368⟩,
  ⟨4849101,5063524⟩,
  ⟨4848226,5062682⟩,
  ⟨4847353,5061842⟩,
  ⟨4846482,5061003⟩,
  ⟨4845612,5060166⟩,
  ⟨4844744,5059330⟩,
  ⟨4843878,5058497⟩,
  ⟨4843013,5057664⟩,
  ⟨4842151,5056834⟩,
  ⟨4841290,5056005⟩,
  ⟨4840430,5055178⟩,
  ⟨4839573,5054353⟩,
  ⟨4838717,5053529⟩,
  ⟨4837863,5052707⟩,
  ⟨4837011,5051887⟩,
  ⟨4836160,5051068⟩,
  ⟨4835311,5050251⟩,
  ⟨4834463,5049436⟩,
  ⟨4833618,5048622⟩,
  ⟨4832773,5047810⟩,
  ⟨4831931,5046999⟩,
  ⟨4831090,5046190⟩,
  ⟨4830251,5045382⟩,
  ⟨4829414,5044576⟩,
  ⟨4828578,5043772⟩,
  ⟨4827743,5042969⟩,
  ⟨4826911,5042168⟩,
  ⟨4826080,5041368⟩
]

theorem screenA175400Block00448_00480 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00448 screenA175400Boundary00480 screenA175400Rows00448_00480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 448 screenA175400Rows00448_00480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows00480_00512 : List CellEndpoint := [
  ⟨4825250,5040570⟩,
  ⟨4824422,5039774⟩,
  ⟨4823596,5038979⟩,
  ⟨4822771,5038185⟩,
  ⟨4821948,5037393⟩,
  ⟨4821127,5036603⟩,
  ⟨4820306,5035814⟩,
  ⟨4819488,5035026⟩,
  ⟨4818671,5034240⟩,
  ⟨4817856,5033456⟩,
  ⟨4817042,5032673⟩,
  ⟨4816230,5031892⟩,
  ⟨4815419,5031112⟩,
  ⟨4814609,5030333⟩,
  ⟨4813802,5029556⟩,
  ⟨4812995,5028780⟩,
  ⟨4812191,5028006⟩,
  ⟨4811387,5027234⟩,
  ⟨4810586,5026462⟩,
  ⟨4809785,5025693⟩,
  ⟨4808986,5024924⟩,
  ⟨4808189,5024157⟩,
  ⟨4807393,5023392⟩,
  ⟨4806599,5022628⟩,
  ⟨4805806,5021865⟩,
  ⟨4805014,5021104⟩,
  ⟨4804224,5020344⟩,
  ⟨4803435,5019585⟩,
  ⟨4802648,5018828⟩,
  ⟨4801862,5018072⟩,
  ⟨4801078,5017318⟩,
  ⟨4800295,5016565⟩
]

theorem screenA175400Block00480_00512 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00480 screenA175400Boundary00512 screenA175400Rows00480_00512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 480 screenA175400Rows00480_00512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows00000_00064 : List CellEndpoint := screenA175400Rows00000_00032++screenA175400Rows00032_00064
theorem screenA175400Block00000_00064 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00000 screenA175400Boundary00064 screenA175400Rows00000_00064 :=
  screenA175400Block00000_00032.append screenA175400Block00032_00064

def screenA175400Rows00064_00128 : List CellEndpoint := screenA175400Rows00064_00096++screenA175400Rows00096_00128
theorem screenA175400Block00064_00128 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00064 screenA175400Boundary00128 screenA175400Rows00064_00128 :=
  screenA175400Block00064_00096.append screenA175400Block00096_00128

def screenA175400Rows00000_00128 : List CellEndpoint := screenA175400Rows00000_00064++screenA175400Rows00064_00128
theorem screenA175400Block00000_00128 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00000 screenA175400Boundary00128 screenA175400Rows00000_00128 :=
  screenA175400Block00000_00064.append screenA175400Block00064_00128

def screenA175400Rows00128_00192 : List CellEndpoint := screenA175400Rows00128_00160++screenA175400Rows00160_00192
theorem screenA175400Block00128_00192 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00128 screenA175400Boundary00192 screenA175400Rows00128_00192 :=
  screenA175400Block00128_00160.append screenA175400Block00160_00192

def screenA175400Rows00192_00256 : List CellEndpoint := screenA175400Rows00192_00224++screenA175400Rows00224_00256
theorem screenA175400Block00192_00256 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00192 screenA175400Boundary00256 screenA175400Rows00192_00256 :=
  screenA175400Block00192_00224.append screenA175400Block00224_00256

def screenA175400Rows00128_00256 : List CellEndpoint := screenA175400Rows00128_00192++screenA175400Rows00192_00256
theorem screenA175400Block00128_00256 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00128 screenA175400Boundary00256 screenA175400Rows00128_00256 :=
  screenA175400Block00128_00192.append screenA175400Block00192_00256

def screenA175400Rows00000_00256 : List CellEndpoint := screenA175400Rows00000_00128++screenA175400Rows00128_00256
theorem screenA175400Block00000_00256 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00000 screenA175400Boundary00256 screenA175400Rows00000_00256 :=
  screenA175400Block00000_00128.append screenA175400Block00128_00256

def screenA175400Rows00256_00320 : List CellEndpoint := screenA175400Rows00256_00288++screenA175400Rows00288_00320
theorem screenA175400Block00256_00320 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00256 screenA175400Boundary00320 screenA175400Rows00256_00320 :=
  screenA175400Block00256_00288.append screenA175400Block00288_00320

def screenA175400Rows00320_00384 : List CellEndpoint := screenA175400Rows00320_00352++screenA175400Rows00352_00384
theorem screenA175400Block00320_00384 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00320 screenA175400Boundary00384 screenA175400Rows00320_00384 :=
  screenA175400Block00320_00352.append screenA175400Block00352_00384

def screenA175400Rows00256_00384 : List CellEndpoint := screenA175400Rows00256_00320++screenA175400Rows00320_00384
theorem screenA175400Block00256_00384 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00256 screenA175400Boundary00384 screenA175400Rows00256_00384 :=
  screenA175400Block00256_00320.append screenA175400Block00320_00384

def screenA175400Rows00384_00448 : List CellEndpoint := screenA175400Rows00384_00416++screenA175400Rows00416_00448
theorem screenA175400Block00384_00448 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00384 screenA175400Boundary00448 screenA175400Rows00384_00448 :=
  screenA175400Block00384_00416.append screenA175400Block00416_00448

def screenA175400Rows00448_00512 : List CellEndpoint := screenA175400Rows00448_00480++screenA175400Rows00480_00512
theorem screenA175400Block00448_00512 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00448 screenA175400Boundary00512 screenA175400Rows00448_00512 :=
  screenA175400Block00448_00480.append screenA175400Block00480_00512

def screenA175400Rows00384_00512 : List CellEndpoint := screenA175400Rows00384_00448++screenA175400Rows00448_00512
theorem screenA175400Block00384_00512 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00384 screenA175400Boundary00512 screenA175400Rows00384_00512 :=
  screenA175400Block00384_00448.append screenA175400Block00448_00512

def screenA175400Rows00256_00512 : List CellEndpoint := screenA175400Rows00256_00384++screenA175400Rows00384_00512
theorem screenA175400Block00256_00512 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00256 screenA175400Boundary00512 screenA175400Rows00256_00512 :=
  screenA175400Block00256_00384.append screenA175400Block00384_00512

def screenA175400Rows00000_00512 : List CellEndpoint := screenA175400Rows00000_00256++screenA175400Rows00256_00512
theorem screenA175400Block00000_00512 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00000 screenA175400Boundary00512 screenA175400Rows00000_00512 :=
  screenA175400Block00000_00256.append screenA175400Block00256_00512

end V8.RealModel.ScreenGrid
