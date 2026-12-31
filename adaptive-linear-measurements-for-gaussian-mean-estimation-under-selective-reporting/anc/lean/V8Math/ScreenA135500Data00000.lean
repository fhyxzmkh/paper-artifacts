import V8Math.ScreenA135500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA135500Rows00000_00032 : List CellEndpoint := [
  ⟨6839630,8000000⟩,
  ⟨6638174,6995321⟩,
  ⟨6517564,6798300⟩,
  ⟨6430677,6680464⟩,
  ⟨6362501,6595633⟩,
  ⟨6306274,6529106⟩,
  ⟨6258359,6474264⟩,
  ⟨6216568,6427547⟩,
  ⟨6179482,6386814⟩,
  ⟨6146127,6350677⟩,
  ⟨6115804,6318185⟩,
  ⟨6087996,6288654⟩,
  ⟨6062307,6261578⟩,
  ⟨6038431,6236572⟩,
  ⟨6016122,6213334⟩,
  ⟨5995181,6191625⟩,
  ⟨5975447,6171252⟩,
  ⟨5956785,6152056⟩,
  ⟨5939080,6133905⟩,
  ⟨5922237,6116689⟩,
  ⟨5906174,6100313⟩,
  ⟨5890819,6084697⟩,
  ⟨5876112,6069772⟩,
  ⟨5861998,6055478⟩,
  ⟨5848429,6041762⟩,
  ⟨5835365,6028578⟩,
  ⟨5822768,6015886⟩,
  ⟨5810604,6003649⟩,
  ⟨5798844,5991834⟩,
  ⟨5787462,5980413⟩,
  ⟨5776432,5969359⟩,
  ⟨5765734,5958649⟩
]

theorem screenA135500Block00000_00032 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00000 screenA135500Boundary00032 screenA135500Rows00000_00032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 0 screenA135500Rows00000_00032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows00032_00064 : List CellEndpoint := [
  ⟨5755347,5948262⟩,
  ⟨5745253,5938178⟩,
  ⟨5735435,5928379⟩,
  ⟨5725879,5918850⟩,
  ⟨5716570,5909576⟩,
  ⟨5707496,5900542⟩,
  ⟨5698644,5891736⟩,
  ⟨5690004,5883147⟩,
  ⟨5681565,5874764⟩,
  ⟨5673318,5866578⟩,
  ⟨5665254,5858578⟩,
  ⟨5657366,5850756⟩,
  ⟨5649644,5843105⟩,
  ⟨5642082,5835616⟩,
  ⟨5634674,5828283⟩,
  ⟨5627413,5821099⟩,
  ⟨5620293,5814059⟩,
  ⟨5613308,5807155⟩,
  ⟨5606454,5800384⟩,
  ⟨5599725,5793739⟩,
  ⟨5593117,5787217⟩,
  ⟨5586626,5780812⟩,
  ⟨5580246,5774520⟩,
  ⟨5573975,5768337⟩,
  ⟨5567808,5762260⟩,
  ⟨5561743,5756284⟩,
  ⟨5555774,5750406⟩,
  ⟨5549901,5744623⟩,
  ⟨5544118,5738933⟩,
  ⟨5538424,5733331⟩,
  ⟨5532816,5727815⟩,
  ⟨5527291,5722382⟩
]

theorem screenA135500Block00032_00064 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00032 screenA135500Boundary00064 screenA135500Rows00032_00064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 32 screenA135500Rows00032_00064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows00064_00096 : List CellEndpoint := [
  ⟨5521846,5717030⟩,
  ⟨5516480,5711757⟩,
  ⟨5511190,5706559⟩,
  ⟨5505973,5701435⟩,
  ⟨5500828,5696383⟩,
  ⟨5495752,5691401⟩,
  ⟨5490744,5686486⟩,
  ⟨5485802,5681637⟩,
  ⟨5480924,5676852⟩,
  ⟨5476108,5672129⟩,
  ⟨5471353,5667467⟩,
  ⟨5466657,5662864⟩,
  ⟨5462019,5658318⟩,
  ⟨5457437,5653828⟩,
  ⟨5452910,5649393⟩,
  ⟨5448436,5645012⟩,
  ⟨5444015,5640682⟩,
  ⟨5439644,5636403⟩,
  ⟨5435323,5632173⟩,
  ⟨5431051,5627992⟩,
  ⟨5426826,5623858⟩,
  ⟨5422648,5619770⟩,
  ⟨5418515,5615727⟩,
  ⟨5414426,5611728⟩,
  ⟨5410381,5607772⟩,
  ⟨5406378,5603859⟩,
  ⟨5402416,5599986⟩,
  ⟨5398495,5596154⟩,
  ⟨5394614,5592361⟩,
  ⟨5390771,5588607⟩,
  ⟨5386967,5584890⟩,
  ⟨5383200,5581211⟩
]

theorem screenA135500Block00064_00096 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00064 screenA135500Boundary00096 screenA135500Rows00064_00096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 64 screenA135500Rows00064_00096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows00096_00128 : List CellEndpoint := [
  ⟨5379470,5577568⟩,
  ⟨5375776,5573961⟩,
  ⟨5372117,5570388⟩,
  ⟨5368492,5566849⟩,
  ⟨5364901,5563344⟩,
  ⟨5361343,5559872⟩,
  ⟨5357818,5556432⟩,
  ⟨5354325,5553023⟩,
  ⟨5350863,5549646⟩,
  ⟨5347431,5546299⟩,
  ⟨5344030,5542981⟩,
  ⟨5340659,5539694⟩,
  ⟨5337316,5536434⟩,
  ⟨5334002,5533203⟩,
  ⟨5330717,5530000⟩,
  ⟨5327459,5526824⟩,
  ⟨5324227,5523675⟩,
  ⟨5321023,5520552⟩,
  ⟨5317845,5517455⟩,
  ⟨5314693,5514384⟩,
  ⟨5311565,5511337⟩,
  ⟨5308463,5508315⟩,
  ⟨5305386,5505318⟩,
  ⟨5302332,5502344⟩,
  ⟨5299302,5499393⟩,
  ⟨5296295,5496466⟩,
  ⟨5293312,5493561⟩,
  ⟨5290351,5490678⟩,
  ⟨5287412,5487817⟩,
  ⟨5284495,5484978⟩,
  ⟨5281600,5482160⟩,
  ⟨5278726,5479363⟩
]

theorem screenA135500Block00096_00128 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00096 screenA135500Boundary00128 screenA135500Rows00096_00128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 96 screenA135500Rows00096_00128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows00128_00160 : List CellEndpoint := [
  ⟨5275873,5476587⟩,
  ⟨5273040,5473831⟩,
  ⟨5270228,5471095⟩,
  ⟨5267436,5468378⟩,
  ⟨5264663,5465681⟩,
  ⟨5261910,5463004⟩,
  ⟨5259176,5460345⟩,
  ⟨5256461,5457704⟩,
  ⟨5253764,5455082⟩,
  ⟨5251086,5452478⟩,
  ⟨5248426,5449891⟩,
  ⟨5245784,5447323⟩,
  ⟨5243159,5444771⟩,
  ⟨5240551,5442237⟩,
  ⟨5237961,5439719⟩,
  ⟨5235387,5437218⟩,
  ⟨5232831,5434733⟩,
  ⟨5230290,5432265⟩,
  ⟨5227766,5429812⟩,
  ⟨5225258,5427375⟩,
  ⟨5222765,5424953⟩,
  ⟨5220288,5422547⟩,
  ⟨5217827,5420156⟩,
  ⟨5215380,5417780⟩,
  ⟨5212949,5415419⟩,
  ⟨5210532,5413072⟩,
  ⟨5208130,5410739⟩,
  ⟨5205743,5408421⟩,
  ⟨5203369,5406116⟩,
  ⟨5201010,5403826⟩,
  ⟨5198665,5401549⟩,
  ⟨5196333,5399285⟩
]

theorem screenA135500Block00128_00160 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00128 screenA135500Boundary00160 screenA135500Rows00128_00160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 128 screenA135500Rows00128_00160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows00160_00192 : List CellEndpoint := [
  ⟨5194015,5397035⟩,
  ⟨5191710,5394798⟩,
  ⟨5189419,5392574⟩,
  ⟨5187140,5390362⟩,
  ⟨5184875,5388164⟩,
  ⟨5182622,5385978⟩,
  ⟨5180382,5383804⟩,
  ⟨5178154,5381643⟩,
  ⟨5175939,5379493⟩,
  ⟨5173736,5377356⟩,
  ⟨5171545,5375230⟩,
  ⟨5169365,5373117⟩,
  ⟨5167198,5371014⟩,
  ⟨5165042,5368923⟩,
  ⟨5162898,5366844⟩,
  ⟨5160765,5364775⟩,
  ⟨5158644,5362718⟩,
  ⟨5156533,5360671⟩,
  ⟨5154434,5358636⟩,
  ⟨5152345,5356611⟩,
  ⟨5150268,5354596⟩,
  ⟨5148201,5352592⟩,
  ⟨5146144,5350599⟩,
  ⟨5144098,5348615⟩,
  ⟨5142063,5346642⟩,
  ⟨5140037,5344679⟩,
  ⟨5138022,5342725⟩,
  ⟨5136016,5340782⟩,
  ⟨5134021,5338848⟩,
  ⟨5132035,5336924⟩,
  ⟨5130059,5335009⟩,
  ⟨5128093,5333104⟩
]

theorem screenA135500Block00160_00192 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00160 screenA135500Boundary00192 screenA135500Rows00160_00192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 160 screenA135500Rows00160_00192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows00192_00224 : List CellEndpoint := [
  ⟨5126136,5331208⟩,
  ⟨5124189,5329321⟩,
  ⟨5122251,5327443⟩,
  ⟨5120322,5325575⟩,
  ⟨5118402,5323715⟩,
  ⟨5116492,5321864⟩,
  ⟨5114590,5320022⟩,
  ⟨5112697,5318189⟩,
  ⟨5110813,5316364⟩,
  ⟨5108938,5314548⟩,
  ⟨5107072,5312740⟩,
  ⟨5105213,5310940⟩,
  ⟨5103364,5309149⟩,
  ⟨5101522,5307366⟩,
  ⟨5099689,5305591⟩,
  ⟨5097865,5303825⟩,
  ⟨5096048,5302066⟩,
  ⟨5094240,5300315⟩,
  ⟨5092439,5298572⟩,
  ⟨5090646,5296836⟩,
  ⟨5088862,5295108⟩,
  ⟨5087085,5293388⟩,
  ⟨5085315,5291676⟩,
  ⟨5083554,5289971⟩,
  ⟨5081800,5288273⟩,
  ⟨5080053,5286583⟩,
  ⟨5078314,5284899⟩,
  ⟨5076582,5283224⟩,
  ⟨5074858,5281555⟩,
  ⟨5073140,5279893⟩,
  ⟨5071430,5278238⟩,
  ⟨5069727,5276591⟩
]

theorem screenA135500Block00192_00224 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00192 screenA135500Boundary00224 screenA135500Rows00192_00224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 192 screenA135500Rows00192_00224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows00224_00256 : List CellEndpoint := [
  ⟨5068032,5274950⟩,
  ⟨5066343,5273316⟩,
  ⟨5064661,5271689⟩,
  ⟨5062986,5270068⟩,
  ⟨5061317,5268454⟩,
  ⟨5059656,5266847⟩,
  ⟨5058001,5265246⟩,
  ⟨5056353,5263652⟩,
  ⟨5054711,5262064⟩,
  ⟨5053076,5260483⟩,
  ⟨5051448,5258908⟩,
  ⟨5049826,5257339⟩,
  ⟨5048210,5255776⟩,
  ⟨5046601,5254220⟩,
  ⟨5044997,5252670⟩,
  ⟨5043401,5251126⟩,
  ⟨5041810,5249587⟩,
  ⟨5040225,5248055⟩,
  ⟨5038647,5246529⟩,
  ⟨5037074,5245008⟩,
  ⟨5035507,5243494⟩,
  ⟨5033947,5241985⟩,
  ⟨5032392,5240482⟩,
  ⟨5030843,5238985⟩,
  ⟨5029300,5237493⟩,
  ⟨5027763,5236007⟩,
  ⟨5026231,5234527⟩,
  ⟨5024705,5233052⟩,
  ⟨5023185,5231582⟩,
  ⟨5021670,5230118⟩,
  ⟨5020160,5228659⟩,
  ⟨5018657,5227206⟩
]

theorem screenA135500Block00224_00256 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00224 screenA135500Boundary00256 screenA135500Rows00224_00256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 224 screenA135500Rows00224_00256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows00256_00288 : List CellEndpoint := [
  ⟨5017158,5225758⟩,
  ⟨5015665,5224315⟩,
  ⟨5014178,5222878⟩,
  ⟨5012695,5221445⟩,
  ⟨5011218,5220018⟩,
  ⟨5009747,5218596⟩,
  ⟨5008280,5217179⟩,
  ⟨5006819,5215767⟩,
  ⟨5005362,5214360⟩,
  ⟨5003911,5212958⟩,
  ⟨5002465,5211561⟩,
  ⟨5001024,5210169⟩,
  ⟨4999588,5208782⟩,
  ⟨4998157,5207399⟩,
  ⟨4996731,5206022⟩,
  ⟨4995309,5204649⟩,
  ⟨4993893,5203280⟩,
  ⟨4992481,5201917⟩,
  ⟨4991074,5200558⟩,
  ⟨4989672,5199204⟩,
  ⟨4988274,5197854⟩,
  ⟨4986881,5196509⟩,
  ⟨4985493,5195168⟩,
  ⟨4984110,5193832⟩,
  ⟨4982731,5192501⟩,
  ⟨4981356,5191173⟩,
  ⟨4979986,5189851⟩,
  ⟨4978621,5188532⟩,
  ⟨4977260,5187218⟩,
  ⟨4975903,5185908⟩,
  ⟨4974551,5184603⟩,
  ⟨4973203,5183301⟩
]

theorem screenA135500Block00256_00288 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00256 screenA135500Boundary00288 screenA135500Rows00256_00288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 256 screenA135500Rows00256_00288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows00288_00320 : List CellEndpoint := [
  ⟨4971860,5182004⟩,
  ⟨4970520,5180712⟩,
  ⟨4969185,5179423⟩,
  ⟨4967855,5178138⟩,
  ⟨4966528,5176858⟩,
  ⟨4965206,5175581⟩,
  ⟨4963888,5174309⟩,
  ⟨4962574,5173041⟩,
  ⟨4961264,5171777⟩,
  ⟨4959958,5170516⟩,
  ⟨4958657,5169260⟩,
  ⟨4957359,5168008⟩,
  ⟨4956065,5166759⟩,
  ⟨4954776,5165514⟩,
  ⟨4953490,5164274⟩,
  ⟨4952208,5163037⟩,
  ⟨4950930,5161803⟩,
  ⟨4949656,5160574⟩,
  ⟨4948386,5159348⟩,
  ⟨4947119,5158126⟩,
  ⟨4945857,5156908⟩,
  ⟨4944598,5155694⟩,
  ⟨4943343,5154483⟩,
  ⟨4942092,5153276⟩,
  ⟨4940844,5152072⟩,
  ⟨4939600,5150872⟩,
  ⟨4938360,5149675⟩,
  ⟨4937123,5148482⟩,
  ⟨4935890,5147293⟩,
  ⟨4934661,5146107⟩,
  ⟨4933435,5144925⟩,
  ⟨4932213,5143746⟩
]

theorem screenA135500Block00288_00320 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00288 screenA135500Boundary00320 screenA135500Rows00288_00320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 288 screenA135500Rows00288_00320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows00320_00352 : List CellEndpoint := [
  ⟨4930994,5142570⟩,
  ⟨4929779,5141398⟩,
  ⟨4928567,5140229⟩,
  ⟨4927359,5139064⟩,
  ⟨4926154,5137902⟩,
  ⟨4924953,5136743⟩,
  ⟨4923755,5135588⟩,
  ⟨4922560,5134436⟩,
  ⟨4921369,5133287⟩,
  ⟨4920181,5132142⟩,
  ⟨4918997,5131000⟩,
  ⟨4917816,5129861⟩,
  ⟨4916638,5128725⟩,
  ⟨4915463,5127592⟩,
  ⟨4914292,5126463⟩,
  ⟨4913124,5125336⟩,
  ⟨4911959,5124213⟩,
  ⟨4910797,5123093⟩,
  ⟨4909638,5121976⟩,
  ⟨4908483,5120862⟩,
  ⟨4907331,5119751⟩,
  ⟨4906181,5118643⟩,
  ⟨4905035,5117538⟩,
  ⟨4903892,5116437⟩,
  ⟨4902752,5115338⟩,
  ⟨4901616,5114242⟩,
  ⟨4900482,5113149⟩,
  ⟨4899351,5112059⟩,
  ⟨4898223,5110972⟩,
  ⟨4897098,5109888⟩,
  ⟨4895977,5108806⟩,
  ⟨4894858,5107728⟩
]

theorem screenA135500Block00320_00352 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00320 screenA135500Boundary00352 screenA135500Rows00320_00352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 320 screenA135500Rows00320_00352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows00352_00384 : List CellEndpoint := [
  ⟨4893742,5106652⟩,
  ⟨4892629,5105580⟩,
  ⟨4891519,5104510⟩,
  ⟨4890411,5103443⟩,
  ⟨4889307,5102378⟩,
  ⟨4888206,5101317⟩,
  ⟨4887107,5100258⟩,
  ⟨4886011,5099202⟩,
  ⟨4884918,5098149⟩,
  ⟨4883828,5097098⟩,
  ⟨4882741,5096051⟩,
  ⟨4881656,5095006⟩,
  ⟨4880574,5093963⟩,
  ⟨4879495,5092923⟩,
  ⟨4878418,5091886⟩,
  ⟨4877345,5090852⟩,
  ⟨4876274,5089820⟩,
  ⟨4875205,5088790⟩,
  ⟨4874140,5087764⟩,
  ⟨4873077,5086740⟩,
  ⟨4872016,5085718⟩,
  ⟨4870958,5084699⟩,
  ⟨4869903,5083682⟩,
  ⟨4868851,5082669⟩,
  ⟨4867801,5081657⟩,
  ⟨4866753,5080648⟩,
  ⟨4865708,5079642⟩,
  ⟨4864666,5078638⟩,
  ⟨4863626,5077636⟩,
  ⟨4862589,5076637⟩,
  ⟨4861554,5075641⟩,
  ⟨4860522,5074646⟩
]

theorem screenA135500Block00352_00384 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00352 screenA135500Boundary00384 screenA135500Rows00352_00384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 352 screenA135500Rows00352_00384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows00384_00416 : List CellEndpoint := [
  ⟨4859492,5073655⟩,
  ⟨4858465,5072665⟩,
  ⟨4857440,5071678⟩,
  ⟨4856418,5070693⟩,
  ⟨4855398,5069711⟩,
  ⟨4854380,5068731⟩,
  ⟨4853365,5067754⟩,
  ⟨4852352,5066778⟩,
  ⟨4851342,5065806⟩,
  ⟨4850334,5064835⟩,
  ⟨4849328,5063867⟩,
  ⟨4848325,5062900⟩,
  ⟨4847324,5061937⟩,
  ⟨4846326,5060975⟩,
  ⟨4845329,5060016⟩,
  ⟨4844335,5059059⟩,
  ⟨4843344,5058104⟩,
  ⟨4842354,5057151⟩,
  ⟨4841367,5056201⟩,
  ⟨4840382,5055253⟩,
  ⟨4839400,5054307⟩,
  ⟨4838419,5053363⟩,
  ⟨4837441,5052421⟩,
  ⟨4836465,5051482⟩,
  ⟨4835491,5050544⟩,
  ⟨4834520,5049609⟩,
  ⟨4833550,5048676⟩,
  ⟨4832583,5047745⟩,
  ⟨4831618,5046816⟩,
  ⟨4830655,5045889⟩,
  ⟨4829695,5044965⟩,
  ⟨4828736,5044042⟩
]

theorem screenA135500Block00384_00416 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00384 screenA135500Boundary00416 screenA135500Rows00384_00416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 384 screenA135500Rows00384_00416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows00416_00448 : List CellEndpoint := [
  ⟨4827780,5043121⟩,
  ⟨4826825,5042203⟩,
  ⟨4825873,5041286⟩,
  ⟨4824923,5040372⟩,
  ⟨4823975,5039459⟩,
  ⟨4823029,5038549⟩,
  ⟨4822085,5037641⟩,
  ⟨4821143,5036734⟩,
  ⟨4820203,5035830⟩,
  ⟨4819266,5034927⟩,
  ⟨4818330,5034027⟩,
  ⟨4817396,5033128⟩,
  ⟨4816464,5032232⟩,
  ⟨4815535,5031337⟩,
  ⟨4814607,5030444⟩,
  ⟨4813681,5029554⟩,
  ⟨4812758,5028665⟩,
  ⟨4811836,5027778⟩,
  ⟨4810916,5026893⟩,
  ⟨4809998,5026010⟩,
  ⟨4809082,5025129⟩,
  ⟨4808168,5024249⟩,
  ⟨4807256,5023372⟩,
  ⟨4806346,5022496⟩,
  ⟨4805438,5021622⟩,
  ⟨4804531,5020750⟩,
  ⟨4803627,5019880⟩,
  ⟨4802724,5019012⟩,
  ⟨4801824,5018145⟩,
  ⟨4800925,5017281⟩,
  ⟨4800028,5016418⟩,
  ⟨4799133,5015557⟩
]

theorem screenA135500Block00416_00448 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00416 screenA135500Boundary00448 screenA135500Rows00416_00448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 416 screenA135500Rows00416_00448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows00448_00480 : List CellEndpoint := [
  ⟨4798239,5014697⟩,
  ⟨4797348,5013840⟩,
  ⟨4796458,5012984⟩,
  ⟨4795570,5012130⟩,
  ⟨4794684,5011278⟩,
  ⟨4793800,5010427⟩,
  ⟨4792918,5009579⟩,
  ⟨4792037,5008732⟩,
  ⟨4791158,5007886⟩,
  ⟨4790281,5007043⟩,
  ⟨4789406,5006201⟩,
  ⟨4788532,5005361⟩,
  ⟨4787661,5004523⟩,
  ⟨4786791,5003686⟩,
  ⟨4785922,5002851⟩,
  ⟨4785056,5002017⟩,
  ⟨4784191,5001186⟩,
  ⟨4783328,5000356⟩,
  ⟨4782466,4999527⟩,
  ⟨4781606,4998700⟩,
  ⟨4780748,4997875⟩,
  ⟨4779892,4997052⟩,
  ⟨4779037,4996230⟩,
  ⟨4778184,4995410⟩,
  ⟨4777333,4994591⟩,
  ⟨4776483,4993774⟩,
  ⟨4775635,4992959⟩,
  ⟨4774789,4992145⟩,
  ⟨4773944,4991333⟩,
  ⟨4773101,4990522⟩,
  ⟨4772259,4989713⟩,
  ⟨4771419,4988905⟩
]

theorem screenA135500Block00448_00480 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00448 screenA135500Boundary00480 screenA135500Rows00448_00480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 448 screenA135500Rows00448_00480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows00480_00512 : List CellEndpoint := [
  ⟨4770581,4988100⟩,
  ⟨4769744,4987295⟩,
  ⟨4768909,4986492⟩,
  ⟨4768076,4985691⟩,
  ⟨4767244,4984891⟩,
  ⟨4766414,4984093⟩,
  ⟨4765585,4983296⟩,
  ⟨4764758,4982501⟩,
  ⟨4763932,4981708⟩,
  ⟨4763108,4980915⟩,
  ⟨4762286,4980125⟩,
  ⟨4761465,4979336⟩,
  ⟨4760645,4978548⟩,
  ⟨4759827,4977762⟩,
  ⟨4759011,4976977⟩,
  ⟨4758196,4976194⟩,
  ⟨4757383,4975412⟩,
  ⟨4756571,4974632⟩,
  ⟨4755760,4973853⟩,
  ⟨4754952,4973076⟩,
  ⟨4754144,4972300⟩,
  ⟨4753338,4971525⟩,
  ⟨4752534,4970752⟩,
  ⟨4751731,4969980⟩,
  ⟨4750929,4969210⟩,
  ⟨4750129,4968441⟩,
  ⟨4749331,4967674⟩,
  ⟨4748534,4966908⟩,
  ⟨4747738,4966143⟩,
  ⟨4746944,4965380⟩,
  ⟨4746151,4964618⟩,
  ⟨4745360,4963858⟩
]

theorem screenA135500Block00480_00512 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00480 screenA135500Boundary00512 screenA135500Rows00480_00512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 480 screenA135500Rows00480_00512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows00000_00064 : List CellEndpoint := screenA135500Rows00000_00032++screenA135500Rows00032_00064
theorem screenA135500Block00000_00064 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00000 screenA135500Boundary00064 screenA135500Rows00000_00064 :=
  screenA135500Block00000_00032.append screenA135500Block00032_00064

def screenA135500Rows00064_00128 : List CellEndpoint := screenA135500Rows00064_00096++screenA135500Rows00096_00128
theorem screenA135500Block00064_00128 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00064 screenA135500Boundary00128 screenA135500Rows00064_00128 :=
  screenA135500Block00064_00096.append screenA135500Block00096_00128

def screenA135500Rows00000_00128 : List CellEndpoint := screenA135500Rows00000_00064++screenA135500Rows00064_00128
theorem screenA135500Block00000_00128 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00000 screenA135500Boundary00128 screenA135500Rows00000_00128 :=
  screenA135500Block00000_00064.append screenA135500Block00064_00128

def screenA135500Rows00128_00192 : List CellEndpoint := screenA135500Rows00128_00160++screenA135500Rows00160_00192
theorem screenA135500Block00128_00192 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00128 screenA135500Boundary00192 screenA135500Rows00128_00192 :=
  screenA135500Block00128_00160.append screenA135500Block00160_00192

def screenA135500Rows00192_00256 : List CellEndpoint := screenA135500Rows00192_00224++screenA135500Rows00224_00256
theorem screenA135500Block00192_00256 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00192 screenA135500Boundary00256 screenA135500Rows00192_00256 :=
  screenA135500Block00192_00224.append screenA135500Block00224_00256

def screenA135500Rows00128_00256 : List CellEndpoint := screenA135500Rows00128_00192++screenA135500Rows00192_00256
theorem screenA135500Block00128_00256 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00128 screenA135500Boundary00256 screenA135500Rows00128_00256 :=
  screenA135500Block00128_00192.append screenA135500Block00192_00256

def screenA135500Rows00000_00256 : List CellEndpoint := screenA135500Rows00000_00128++screenA135500Rows00128_00256
theorem screenA135500Block00000_00256 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00000 screenA135500Boundary00256 screenA135500Rows00000_00256 :=
  screenA135500Block00000_00128.append screenA135500Block00128_00256

def screenA135500Rows00256_00320 : List CellEndpoint := screenA135500Rows00256_00288++screenA135500Rows00288_00320
theorem screenA135500Block00256_00320 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00256 screenA135500Boundary00320 screenA135500Rows00256_00320 :=
  screenA135500Block00256_00288.append screenA135500Block00288_00320

def screenA135500Rows00320_00384 : List CellEndpoint := screenA135500Rows00320_00352++screenA135500Rows00352_00384
theorem screenA135500Block00320_00384 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00320 screenA135500Boundary00384 screenA135500Rows00320_00384 :=
  screenA135500Block00320_00352.append screenA135500Block00352_00384

def screenA135500Rows00256_00384 : List CellEndpoint := screenA135500Rows00256_00320++screenA135500Rows00320_00384
theorem screenA135500Block00256_00384 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00256 screenA135500Boundary00384 screenA135500Rows00256_00384 :=
  screenA135500Block00256_00320.append screenA135500Block00320_00384

def screenA135500Rows00384_00448 : List CellEndpoint := screenA135500Rows00384_00416++screenA135500Rows00416_00448
theorem screenA135500Block00384_00448 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00384 screenA135500Boundary00448 screenA135500Rows00384_00448 :=
  screenA135500Block00384_00416.append screenA135500Block00416_00448

def screenA135500Rows00448_00512 : List CellEndpoint := screenA135500Rows00448_00480++screenA135500Rows00480_00512
theorem screenA135500Block00448_00512 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00448 screenA135500Boundary00512 screenA135500Rows00448_00512 :=
  screenA135500Block00448_00480.append screenA135500Block00480_00512

def screenA135500Rows00384_00512 : List CellEndpoint := screenA135500Rows00384_00448++screenA135500Rows00448_00512
theorem screenA135500Block00384_00512 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00384 screenA135500Boundary00512 screenA135500Rows00384_00512 :=
  screenA135500Block00384_00448.append screenA135500Block00448_00512

def screenA135500Rows00256_00512 : List CellEndpoint := screenA135500Rows00256_00384++screenA135500Rows00384_00512
theorem screenA135500Block00256_00512 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00256 screenA135500Boundary00512 screenA135500Rows00256_00512 :=
  screenA135500Block00256_00384.append screenA135500Block00384_00512

def screenA135500Rows00000_00512 : List CellEndpoint := screenA135500Rows00000_00256++screenA135500Rows00256_00512
theorem screenA135500Block00000_00512 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00000 screenA135500Boundary00512 screenA135500Rows00000_00512 :=
  screenA135500Block00000_00256.append screenA135500Block00256_00512

end V8.RealModel.ScreenGrid
