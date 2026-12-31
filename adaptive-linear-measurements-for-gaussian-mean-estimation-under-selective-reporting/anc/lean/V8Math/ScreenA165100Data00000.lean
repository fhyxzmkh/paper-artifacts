import V8Math.ScreenA165100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA165100Rows00000_00032 : List CellEndpoint := [
  ⟨6869839,8000000⟩,
  ⟨6669259,7024885⟩,
  ⟨6549197,6828684⟩,
  ⟨6462717,6711360⟩,
  ⟨6394868,6626909⟩,
  ⟨6338915,6560686⟩,
  ⟨6291237,6506099⟩,
  ⟨6249656,6459602⟩,
  ⟨6212759,6419063⟩,
  ⟨6179575,6383102⟩,
  ⟨6149409,6350768⟩,
  ⟨6121746,6321382⟩,
  ⟨6096194,6294441⟩,
  ⟨6072444,6269560⟩,
  ⟨6050254,6246439⟩,
  ⟨6029426,6224840⟩,
  ⟨6009799,6204571⟩,
  ⟨5991238,6185474⟩,
  ⟨5973631,6167417⟩,
  ⟨5956881,6150289⟩,
  ⟨5940906,6133999⟩,
  ⟨5925637,6118465⟩,
  ⟨5911012,6103619⟩,
  ⟨5896977,6089400⟩,
  ⟨5883486,6075757⟩,
  ⟨5870495,6062644⟩,
  ⟨5857970,6050020⟩,
  ⟨5845875,6037848⟩,
  ⟨5834183,6026097⟩,
  ⟨5822866,6014738⟩,
  ⟨5811900,6003744⟩,
  ⟨5801264,5993093⟩
]

theorem screenA165100Block00000_00032 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00000 screenA165100Boundary00032 screenA165100Rows00000_00032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 0 screenA165100Rows00000_00032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows00032_00064 : List CellEndpoint := [
  ⟨5790937,5982762⟩,
  ⟨5780902,5972734⟩,
  ⟨5771142,5962989⟩,
  ⟨5761642,5953513⟩,
  ⟨5752388,5944289⟩,
  ⟨5743367,5935306⟩,
  ⟨5734568,5926549⟩,
  ⟨5725979,5918008⟩,
  ⟨5717590,5909672⟩,
  ⟨5709393,5901532⟩,
  ⟨5701377,5893577⟩,
  ⟨5693536,5885799⟩,
  ⟨5685860,5878191⟩,
  ⟨5678344,5870745⟩,
  ⟨5670981,5863453⟩,
  ⟨5663764,5856311⟩,
  ⟨5656687,5849310⟩,
  ⟨5649745,5842446⟩,
  ⟨5642933,5835714⟩,
  ⟨5636245,5829108⟩,
  ⟨5629678,5822623⟩,
  ⟨5623226,5816254⟩,
  ⟨5616886,5809999⟩,
  ⟨5610653,5803852⟩,
  ⟨5604524,5797810⟩,
  ⟨5598496,5791869⟩,
  ⟨5592565,5786025⟩,
  ⟨5586728,5780276⟩,
  ⟨5580982,5774619⟩,
  ⟨5575323,5769050⟩,
  ⟨5569750,5763566⟩,
  ⟨5564260,5758165⟩
]

theorem screenA165100Block00032_00064 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00032 screenA165100Boundary00064 screenA165100Rows00032_00064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 32 screenA165100Rows00032_00064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows00064_00096 : List CellEndpoint := [
  ⟨5558849,5752845⟩,
  ⟨5553516,5747603⟩,
  ⟨5548259,5742436⟩,
  ⟨5543075,5737342⟩,
  ⟨5537963,5732320⟩,
  ⟨5532919,5727367⟩,
  ⟨5527943,5722482⟩,
  ⟨5523032,5717662⟩,
  ⟨5518185,5712905⟩,
  ⟨5513400,5708211⟩,
  ⟨5508676,5703576⟩,
  ⟨5504010,5699001⟩,
  ⟨5499401,5694482⟩,
  ⟨5494849,5690020⟩,
  ⟨5490351,5685611⟩,
  ⟨5485906,5681256⟩,
  ⟨5481513,5676952⟩,
  ⟨5477170,5672699⟩,
  ⟨5472878,5668495⟩,
  ⟨5468633,5664339⟩,
  ⟨5464435,5660230⟩,
  ⟨5460284,5656167⟩,
  ⟨5456178,5652149⟩,
  ⟨5452116,5648174⟩,
  ⟨5448097,5644243⟩,
  ⟨5444120,5640353⟩,
  ⟨5440184,5636504⟩,
  ⟨5436289,5632695⟩,
  ⟨5432433,5628926⟩,
  ⟨5428616,5625195⟩,
  ⟨5424836,5621501⟩,
  ⟨5421094,5617845⟩
]

theorem screenA165100Block00064_00096 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00064 screenA165100Boundary00096 screenA165100Rows00064_00096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 64 screenA165100Rows00064_00096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows00096_00128 : List CellEndpoint := [
  ⟨5417389,5614224⟩,
  ⟨5413719,5610639⟩,
  ⟨5410084,5607088⟩,
  ⟨5406483,5603571⟩,
  ⟨5402916,5600088⟩,
  ⟨5399381,5596637⟩,
  ⟨5395880,5593219⟩,
  ⟨5392409,5589831⟩,
  ⟨5388970,5586475⟩,
  ⟨5385562,5583148⟩,
  ⟨5382183,5579852⟩,
  ⟨5378834,5576584⟩,
  ⟨5375514,5573346⟩,
  ⟨5372223,5570135⟩,
  ⟨5368959,5566952⟩,
  ⟨5365723,5563796⟩,
  ⟨5362513,5560666⟩,
  ⟨5359330,5557563⟩,
  ⟨5356174,5554486⟩,
  ⟨5353042,5551434⟩,
  ⟨5349936,5548406⟩,
  ⟨5346855,5545403⟩,
  ⟨5343798,5542425⟩,
  ⟨5340765,5539469⟩,
  ⟨5337756,5536537⟩,
  ⟨5334770,5533628⟩,
  ⟨5331806,5530742⟩,
  ⟨5328865,5527877⟩,
  ⟨5325947,5525035⟩,
  ⟨5323049,5522214⟩,
  ⟨5320174,5519414⟩,
  ⟨5317319,5516635⟩
]

theorem screenA165100Block00096_00128 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00096 screenA165100Boundary00128 screenA165100Rows00096_00128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 96 screenA165100Rows00096_00128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows00128_00160 : List CellEndpoint := [
  ⟨5314486,5513876⟩,
  ⟨5311673,5511138⟩,
  ⟨5308880,5508419⟩,
  ⟨5306106,5505720⟩,
  ⟨5303353,5503040⟩,
  ⟨5300619,5500380⟩,
  ⟨5297903,5497738⟩,
  ⟨5295207,5495114⟩,
  ⟨5292529,5492509⟩,
  ⟨5289869,5489921⟩,
  ⟨5287227,5487352⟩,
  ⟨5284603,5484799⟩,
  ⟨5281996,5482264⟩,
  ⟨5279407,5479746⟩,
  ⟨5276834,5477245⟩,
  ⟨5274279,5474760⟩,
  ⟨5271739,5472291⟩,
  ⟨5269217,5469838⟩,
  ⟨5266710,5467402⟩,
  ⟨5264219,5464980⟩,
  ⟨5261744,5462575⟩,
  ⟨5259284,5460184⟩,
  ⟨5256840,5457809⟩,
  ⟨5254410,5455448⟩,
  ⟨5251996,5453102⟩,
  ⟨5249596,5450770⟩,
  ⟨5247211,5448453⟩,
  ⟨5244840,5446149⟩,
  ⟨5242483,5443860⟩,
  ⟨5240140,5441584⟩,
  ⟨5237811,5439322⟩,
  ⟨5235496,5437074⟩
]

theorem screenA165100Block00128_00160 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00128 screenA165100Boundary00160 screenA165100Rows00128_00160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 128 screenA165100Rows00128_00160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows00160_00192 : List CellEndpoint := [
  ⟨5233194,5434838⟩,
  ⟨5230906,5432616⟩,
  ⟨5228630,5430406⟩,
  ⟨5226368,5428209⟩,
  ⟨5224118,5426025⟩,
  ⟨5221881,5423854⟩,
  ⟨5219657,5421694⟩,
  ⟨5217445,5419547⟩,
  ⟨5215246,5417412⟩,
  ⟨5213058,5415288⟩,
  ⟨5210882,5413177⟩,
  ⟨5208719,5411077⟩,
  ⟨5206567,5408989⟩,
  ⟨5204426,5406911⟩,
  ⟨5202297,5404846⟩,
  ⟨5200179,5402791⟩,
  ⟨5198073,5400747⟩,
  ⟨5195978,5398714⟩,
  ⟨5193893,5396692⟩,
  ⟨5191820,5394680⟩,
  ⟨5189757,5392679⟩,
  ⟨5187704,5390689⟩,
  ⟨5185662,5388708⟩,
  ⟨5183631,5386738⟩,
  ⟨5181610,5384778⟩,
  ⟨5179599,5382828⟩,
  ⟨5177598,5380887⟩,
  ⟨5175607,5378957⟩,
  ⟨5173626,5377036⟩,
  ⟨5171654,5375125⟩,
  ⟨5169693,5373223⟩,
  ⟨5167741,5371330⟩
]

theorem screenA165100Block00160_00192 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00160 screenA165100Boundary00192 screenA165100Rows00160_00192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 160 screenA165100Rows00160_00192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows00192_00224 : List CellEndpoint := [
  ⟨5165798,5369447⟩,
  ⟨5163864,5367573⟩,
  ⟨5161940,5365707⟩,
  ⟨5160025,5363851⟩,
  ⟨5158120,5362004⟩,
  ⟨5156223,5360166⟩,
  ⟨5154335,5358336⟩,
  ⟨5152456,5356515⟩,
  ⟨5150585,5354703⟩,
  ⟨5148724,5352899⟩,
  ⟨5146870,5351103⟩,
  ⟨5145026,5349316⟩,
  ⟨5143190,5347537⟩,
  ⟨5141362,5345766⟩,
  ⟨5139542,5344003⟩,
  ⟨5137730,5342248⟩,
  ⟨5135927,5340501⟩,
  ⟨5134132,5338762⟩,
  ⟨5132344,5337030⟩,
  ⟨5130565,5335307⟩,
  ⟨5128793,5333591⟩,
  ⟨5127029,5331882⟩,
  ⟨5125272,5330181⟩,
  ⟨5123523,5328488⟩,
  ⟨5121782,5326802⟩,
  ⟨5120048,5325123⟩,
  ⟨5118322,5323451⟩,
  ⟨5116603,5321786⟩,
  ⟨5114891,5320129⟩,
  ⟨5113186,5318479⟩,
  ⟨5111489,5316835⟩,
  ⟨5109798,5315199⟩
]

theorem screenA165100Block00192_00224 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00192 screenA165100Boundary00224 screenA165100Rows00192_00224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 192 screenA165100Rows00192_00224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows00224_00256 : List CellEndpoint := [
  ⟨5108115,5313569⟩,
  ⟨5106438,5311946⟩,
  ⟨5104769,5310330⟩,
  ⟨5103106,5308721⟩,
  ⟨5101450,5307118⟩,
  ⟨5099801,5305522⟩,
  ⟨5098158,5303932⟩,
  ⟨5096522,5302349⟩,
  ⟨5094893,5300772⟩,
  ⟨5093270,5299201⟩,
  ⟨5091653,5297637⟩,
  ⟨5090043,5296079⟩,
  ⟨5088439,5294527⟩,
  ⟨5086842,5292981⟩,
  ⟨5085250,5291442⟩,
  ⟨5083665,5289908⟩,
  ⟨5082086,5288381⟩,
  ⟨5080513,5286859⟩,
  ⟨5078947,5285343⟩,
  ⟨5077386,5283833⟩,
  ⟨5075831,5282329⟩,
  ⟨5074282,5280831⟩,
  ⟨5072739,5279338⟩,
  ⟨5071201,5277851⟩,
  ⟨5069669,5276370⟩,
  ⟨5068144,5274894⟩,
  ⟨5066623,5273424⟩,
  ⟨5065109,5271959⟩,
  ⟨5063600,5270500⟩,
  ⟨5062096,5269046⟩,
  ⟨5060598,5267597⟩,
  ⟨5059105,5266154⟩
]

theorem screenA165100Block00224_00256 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00224 screenA165100Boundary00256 screenA165100Rows00224_00256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 224 screenA165100Rows00224_00256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows00256_00288 : List CellEndpoint := [
  ⟨5057618,5264716⟩,
  ⟨5056136,5263283⟩,
  ⟨5054660,5261856⟩,
  ⟨5053189,5260433⟩,
  ⟨5051723,5259016⟩,
  ⟨5050262,5257604⟩,
  ⟨5048806,5256197⟩,
  ⟨5047356,5254794⟩,
  ⟨5045911,5253397⟩,
  ⟨5044470,5252005⟩,
  ⟨5043035,5250618⟩,
  ⟨5041605,5249235⟩,
  ⟨5040180,5247858⟩,
  ⟨5038759,5246485⟩,
  ⟨5037344,5245117⟩,
  ⟨5035933,5243754⟩,
  ⟨5034527,5242395⟩,
  ⟨5033126,5241041⟩,
  ⟨5031730,5239692⟩,
  ⟨5030338,5238347⟩,
  ⟨5028951,5237007⟩,
  ⟨5027569,5235671⟩,
  ⟨5026191,5234340⟩,
  ⟨5024818,5233013⟩,
  ⟨5023449,5231691⟩,
  ⟨5022085,5230373⟩,
  ⟨5020726,5229059⟩,
  ⟨5019370,5227750⟩,
  ⟨5018020,5226445⟩,
  ⟨5016673,5225145⟩,
  ⟨5015332,5223848⟩,
  ⟨5013994,5222556⟩
]

theorem screenA165100Block00256_00288 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00256 screenA165100Boundary00288 screenA165100Rows00256_00288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 256 screenA165100Rows00256_00288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows00288_00320 : List CellEndpoint := [
  ⟨5012661,5221268⟩,
  ⟨5011332,5219985⟩,
  ⟨5010007,5218705⟩,
  ⟨5008686,5217429⟩,
  ⟨5007370,5216158⟩,
  ⟨5006058,5214891⟩,
  ⟨5004750,5213627⟩,
  ⟨5003446,5212368⟩,
  ⟨5002146,5211113⟩,
  ⟨5000850,5209861⟩,
  ⟨4999558,5208614⟩,
  ⟨4998270,5207370⟩,
  ⟨4996986,5206131⟩,
  ⟨4995707,5204895⟩,
  ⟨4994431,5203663⟩,
  ⟨4993159,5202435⟩,
  ⟨4991890,5201210⟩,
  ⟨4990626,5199990⟩,
  ⟨4989366,5198773⟩,
  ⟨4988109,5197559⟩,
  ⟨4986856,5196350⟩,
  ⟨4985607,5195144⟩,
  ⟨4984362,5193942⟩,
  ⟨4983120,5192743⟩,
  ⟨4981882,5191548⟩,
  ⟨4980647,5190356⟩,
  ⟨4979417,5189168⟩,
  ⟨4978190,5187984⟩,
  ⟨4976966,5186803⟩,
  ⟨4975746,5185626⟩,
  ⟨4974530,5184452⟩,
  ⟨4973317,5183281⟩
]

theorem screenA165100Block00288_00320 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00288 screenA165100Boundary00320 screenA165100Rows00288_00320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 288 screenA165100Rows00288_00320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows00320_00352 : List CellEndpoint := [
  ⟨4972108,5182114⟩,
  ⟨4970902,5180950⟩,
  ⟨4969700,5179790⟩,
  ⟨4968501,5178633⟩,
  ⟨4967305,5177479⟩,
  ⟨4966113,5176329⟩,
  ⟨4964924,5175182⟩,
  ⟨4963739,5174038⟩,
  ⟨4962557,5172898⟩,
  ⟨4961378,5171760⟩,
  ⟨4960203,5170626⟩,
  ⟨4959031,5169495⟩,
  ⟨4957862,5168368⟩,
  ⟨4956697,5167243⟩,
  ⟨4955534,5166122⟩,
  ⟨4954375,5165004⟩,
  ⟨4953219,5163888⟩,
  ⟨4952066,5162776⟩,
  ⟨4950917,5161667⟩,
  ⟨4949770,5160561⟩,
  ⟨4948627,5159458⟩,
  ⟨4947487,5158359⟩,
  ⟨4946350,5157262⟩,
  ⟨4945216,5156168⟩,
  ⟨4944085,5155077⟩,
  ⟨4942957,5153989⟩,
  ⟨4941832,5152904⟩,
  ⟨4940710,5151822⟩,
  ⟨4939591,5150743⟩,
  ⟨4938475,5149666⟩,
  ⟨4937362,5148593⟩,
  ⟨4936251,5147522⟩
]

theorem screenA165100Block00320_00352 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00320 screenA165100Boundary00352 screenA165100Rows00320_00352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 320 screenA165100Rows00320_00352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows00352_00384 : List CellEndpoint := [
  ⟨4935144,5146454⟩,
  ⟨4934040,5145390⟩,
  ⟨4932938,5144327⟩,
  ⟨4931840,5143268⟩,
  ⟨4930744,5142211⟩,
  ⟨4929651,5141158⟩,
  ⟨4928561,5140107⟩,
  ⟨4927474,5139058⟩,
  ⟨4926390,5138013⟩,
  ⟨4925308,5136970⟩,
  ⟨4924229,5135930⟩,
  ⟨4923153,5134892⟩,
  ⟨4922079,5133857⟩,
  ⟨4921009,5132825⟩,
  ⟨4919941,5131795⟩,
  ⟨4918875,5130768⟩,
  ⟨4917813,5129744⟩,
  ⟨4916753,5128722⟩,
  ⟨4915696,5127703⟩,
  ⟨4914641,5126686⟩,
  ⟨4913589,5125672⟩,
  ⟨4912539,5124660⟩,
  ⟨4911493,5123651⟩,
  ⟨4910448,5122645⟩,
  ⟨4909407,5121641⟩,
  ⟨4908367,5120639⟩,
  ⟨4907331,5119640⟩,
  ⟨4906297,5118643⟩,
  ⟨4905265,5117649⟩,
  ⟨4904236,5116658⟩,
  ⟨4903210,5115668⟩,
  ⟨4902185,5114681⟩
]

theorem screenA165100Block00352_00384 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00352 screenA165100Boundary00384 screenA165100Rows00352_00384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 352 screenA165100Rows00352_00384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows00384_00416 : List CellEndpoint := [
  ⟨4901164,5113697⟩,
  ⟨4900145,5112715⟩,
  ⟨4899128,5111735⟩,
  ⟨4898114,5110757⟩,
  ⟨4897102,5109782⟩,
  ⟨4896092,5108810⟩,
  ⟨4895085,5107839⟩,
  ⟨4894080,5106871⟩,
  ⟨4893078,5105905⟩,
  ⟨4892078,5104942⟩,
  ⟨4891080,5103980⟩,
  ⟨4890085,5103022⟩,
  ⟨4889092,5102065⟩,
  ⟨4888101,5101110⟩,
  ⟨4887113,5100158⟩,
  ⟨4886127,5099208⟩,
  ⟨4885143,5098260⟩,
  ⟨4884162,5097315⟩,
  ⟨4883182,5096371⟩,
  ⟨4882205,5095430⟩,
  ⟨4881231,5094491⟩,
  ⟨4880258,5093554⟩,
  ⟨4879288,5092620⟩,
  ⟨4878319,5091687⟩,
  ⟨4877353,5090756⟩,
  ⟨4876390,5089828⟩,
  ⟨4875428,5088902⟩,
  ⟨4874469,5087978⟩,
  ⟨4873511,5087056⟩,
  ⟨4872556,5086136⟩,
  ⟨4871603,5085218⟩,
  ⟨4870652,5084302⟩
]

theorem screenA165100Block00384_00416 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00384 screenA165100Boundary00416 screenA165100Rows00384_00416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 384 screenA165100Rows00384_00416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows00416_00448 : List CellEndpoint := [
  ⟨4869703,5083388⟩,
  ⟨4868757,5082477⟩,
  ⟨4867812,5081567⟩,
  ⟨4866870,5080659⟩,
  ⟨4865929,5079753⟩,
  ⟨4864991,5078850⟩,
  ⟨4864054,5077948⟩,
  ⟨4863120,5077048⟩,
  ⟨4862188,5076151⟩,
  ⟨4861258,5075255⟩,
  ⟨4860329,5074361⟩,
  ⟨4859403,5073469⟩,
  ⟨4858479,5072579⟩,
  ⟨4857557,5071691⟩,
  ⟨4856636,5070805⟩,
  ⟨4855718,5069921⟩,
  ⟨4854802,5069039⟩,
  ⟨4853887,5068159⟩,
  ⟨4852975,5067280⟩,
  ⟨4852065,5066404⟩,
  ⟨4851156,5065529⟩,
  ⟨4850249,5064656⟩,
  ⟨4849345,5063785⟩,
  ⟨4848442,5062916⟩,
  ⟨4847541,5062049⟩,
  ⟨4846642,5061183⟩,
  ⟨4845745,5060320⟩,
  ⟨4844849,5059458⟩,
  ⟨4843956,5058598⟩,
  ⟨4843064,5057740⟩,
  ⟨4842175,5056883⟩,
  ⟨4841287,5056029⟩
]

theorem screenA165100Block00416_00448 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00416 screenA165100Boundary00448 screenA165100Rows00416_00448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 416 screenA165100Rows00416_00448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows00448_00480 : List CellEndpoint := [
  ⟨4840401,5055176⟩,
  ⟨4839516,5054325⟩,
  ⟨4838634,5053475⟩,
  ⟨4837753,5052628⟩,
  ⟨4836875,5051782⟩,
  ⟨4835998,5050938⟩,
  ⟨4835122,5050095⟩,
  ⟨4834249,5049255⟩,
  ⟨4833377,5048416⟩,
  ⟨4832507,5047579⟩,
  ⟨4831639,5046743⟩,
  ⟨4830772,5045909⟩,
  ⟨4829908,5045077⟩,
  ⟨4829045,5044247⟩,
  ⟨4828183,5043418⟩,
  ⟨4827324,5042591⟩,
  ⟨4826466,5041765⟩,
  ⟨4825610,5040941⟩,
  ⟨4824755,5040119⟩,
  ⟨4823903,5039299⟩,
  ⟨4823052,5038480⟩,
  ⟨4822202,5037662⟩,
  ⟨4821355,5036847⟩,
  ⟨4820508,5036033⟩,
  ⟨4819664,5035220⟩,
  ⟨4818821,5034409⟩,
  ⟨4817980,5033600⟩,
  ⟨4817141,5032792⟩,
  ⟨4816303,5031986⟩,
  ⟨4815466,5031182⟩,
  ⟨4814632,5030379⟩,
  ⟨4813799,5029577⟩
]

theorem screenA165100Block00448_00480 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00448 screenA165100Boundary00480 screenA165100Rows00448_00480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 448 screenA165100Rows00448_00480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows00480_00512 : List CellEndpoint := [
  ⟨4812967,5028778⟩,
  ⟨4812137,5027979⟩,
  ⟨4811309,5027183⟩,
  ⟨4810483,5026387⟩,
  ⟨4809657,5025594⟩,
  ⟨4808834,5024801⟩,
  ⟨4808012,5024011⟩,
  ⟨4807192,5023222⟩,
  ⟨4806373,5022434⟩,
  ⟨4805555,5021648⟩,
  ⟨4804740,5020863⟩,
  ⟨4803925,5020080⟩,
  ⟨4803113,5019298⟩,
  ⟨4802301,5018518⟩,
  ⟨4801492,5017739⟩,
  ⟨4800684,5016962⟩,
  ⟨4799877,5016186⟩,
  ⟨4799072,5015412⟩,
  ⟨4798268,5014639⟩,
  ⟨4797466,5013867⟩,
  ⟨4796665,5013097⟩,
  ⟨4795866,5012329⟩,
  ⟨4795068,5011561⟩,
  ⟨4794272,5010796⟩,
  ⟨4793477,5010031⟩,
  ⟨4792683,5009268⟩,
  ⟨4791891,5008507⟩,
  ⟨4791101,5007746⟩,
  ⟨4790312,5006988⟩,
  ⟨4789524,5006230⟩,
  ⟨4788738,5005474⟩,
  ⟨4787953,5004720⟩
]

theorem screenA165100Block00480_00512 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00480 screenA165100Boundary00512 screenA165100Rows00480_00512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 480 screenA165100Rows00480_00512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows00000_00064 : List CellEndpoint := screenA165100Rows00000_00032++screenA165100Rows00032_00064
theorem screenA165100Block00000_00064 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00000 screenA165100Boundary00064 screenA165100Rows00000_00064 :=
  screenA165100Block00000_00032.append screenA165100Block00032_00064

def screenA165100Rows00064_00128 : List CellEndpoint := screenA165100Rows00064_00096++screenA165100Rows00096_00128
theorem screenA165100Block00064_00128 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00064 screenA165100Boundary00128 screenA165100Rows00064_00128 :=
  screenA165100Block00064_00096.append screenA165100Block00096_00128

def screenA165100Rows00000_00128 : List CellEndpoint := screenA165100Rows00000_00064++screenA165100Rows00064_00128
theorem screenA165100Block00000_00128 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00000 screenA165100Boundary00128 screenA165100Rows00000_00128 :=
  screenA165100Block00000_00064.append screenA165100Block00064_00128

def screenA165100Rows00128_00192 : List CellEndpoint := screenA165100Rows00128_00160++screenA165100Rows00160_00192
theorem screenA165100Block00128_00192 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00128 screenA165100Boundary00192 screenA165100Rows00128_00192 :=
  screenA165100Block00128_00160.append screenA165100Block00160_00192

def screenA165100Rows00192_00256 : List CellEndpoint := screenA165100Rows00192_00224++screenA165100Rows00224_00256
theorem screenA165100Block00192_00256 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00192 screenA165100Boundary00256 screenA165100Rows00192_00256 :=
  screenA165100Block00192_00224.append screenA165100Block00224_00256

def screenA165100Rows00128_00256 : List CellEndpoint := screenA165100Rows00128_00192++screenA165100Rows00192_00256
theorem screenA165100Block00128_00256 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00128 screenA165100Boundary00256 screenA165100Rows00128_00256 :=
  screenA165100Block00128_00192.append screenA165100Block00192_00256

def screenA165100Rows00000_00256 : List CellEndpoint := screenA165100Rows00000_00128++screenA165100Rows00128_00256
theorem screenA165100Block00000_00256 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00000 screenA165100Boundary00256 screenA165100Rows00000_00256 :=
  screenA165100Block00000_00128.append screenA165100Block00128_00256

def screenA165100Rows00256_00320 : List CellEndpoint := screenA165100Rows00256_00288++screenA165100Rows00288_00320
theorem screenA165100Block00256_00320 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00256 screenA165100Boundary00320 screenA165100Rows00256_00320 :=
  screenA165100Block00256_00288.append screenA165100Block00288_00320

def screenA165100Rows00320_00384 : List CellEndpoint := screenA165100Rows00320_00352++screenA165100Rows00352_00384
theorem screenA165100Block00320_00384 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00320 screenA165100Boundary00384 screenA165100Rows00320_00384 :=
  screenA165100Block00320_00352.append screenA165100Block00352_00384

def screenA165100Rows00256_00384 : List CellEndpoint := screenA165100Rows00256_00320++screenA165100Rows00320_00384
theorem screenA165100Block00256_00384 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00256 screenA165100Boundary00384 screenA165100Rows00256_00384 :=
  screenA165100Block00256_00320.append screenA165100Block00320_00384

def screenA165100Rows00384_00448 : List CellEndpoint := screenA165100Rows00384_00416++screenA165100Rows00416_00448
theorem screenA165100Block00384_00448 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00384 screenA165100Boundary00448 screenA165100Rows00384_00448 :=
  screenA165100Block00384_00416.append screenA165100Block00416_00448

def screenA165100Rows00448_00512 : List CellEndpoint := screenA165100Rows00448_00480++screenA165100Rows00480_00512
theorem screenA165100Block00448_00512 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00448 screenA165100Boundary00512 screenA165100Rows00448_00512 :=
  screenA165100Block00448_00480.append screenA165100Block00480_00512

def screenA165100Rows00384_00512 : List CellEndpoint := screenA165100Rows00384_00448++screenA165100Rows00448_00512
theorem screenA165100Block00384_00512 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00384 screenA165100Boundary00512 screenA165100Rows00384_00512 :=
  screenA165100Block00384_00448.append screenA165100Block00448_00512

def screenA165100Rows00256_00512 : List CellEndpoint := screenA165100Rows00256_00384++screenA165100Rows00384_00512
theorem screenA165100Block00256_00512 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00256 screenA165100Boundary00512 screenA165100Rows00256_00512 :=
  screenA165100Block00256_00384.append screenA165100Block00384_00512

def screenA165100Rows00000_00512 : List CellEndpoint := screenA165100Rows00000_00256++screenA165100Rows00256_00512
theorem screenA165100Block00000_00512 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00000 screenA165100Boundary00512 screenA165100Rows00000_00512 :=
  screenA165100Block00000_00256.append screenA165100Block00256_00512

end V8.RealModel.ScreenGrid
