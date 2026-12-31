import V8Math.ScreenA101300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA101300Rows00000_00032 : List CellEndpoint := [
  ⟨6795442,8000000⟩,
  ⟨6592691,6952085⟩,
  ⟨6471269,6753852⟩,
  ⟨6383779,6635258⟩,
  ⟨6315119,6549867⟩,
  ⟨6258486,6482890⟩,
  ⟨6210219,6427671⟩,
  ⟨6168117,6380627⟩,
  ⟨6130752,6339606⟩,
  ⟨6097143,6303211⟩,
  ⟨6066587,6270484⟩,
  ⟨6038563,6240737⟩,
  ⟨6012674,6213462⟩,
  ⟨5988609,6188271⟩,
  ⟨5966123,6164859⟩,
  ⟨5945015,6142987⟩,
  ⟨5925122,6122460⟩,
  ⟨5906308,6103118⟩,
  ⟨5888460,6084828⟩,
  ⟨5871479,6067478⟩,
  ⟨5855284,6050976⟩,
  ⟨5839802,6035238⟩,
  ⟨5824973,6020197⟩,
  ⟨5810741,6005790⟩,
  ⟨5797059,5991967⟩,
  ⟨5783884,5978678⟩,
  ⟨5771180,5965885⟩,
  ⟨5758913,5953550⟩,
  ⟨5747053,5941641⟩,
  ⟨5735574,5930127⟩,
  ⟨5724449,5918985⟩,
  ⟨5713659,5908188⟩
]

theorem screenA101300Block00000_00032 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00000 screenA101300Boundary00032 screenA101300Rows00000_00032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 0 screenA101300Rows00000_00032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows00032_00064 : List CellEndpoint := [
  ⟨5703182,5897717⟩,
  ⟨5693000,5887550⟩,
  ⟨5683098,5877672⟩,
  ⟨5673458,5868064⟩,
  ⟨5664068,5858713⟩,
  ⟨5654914,5849605⟩,
  ⟨5645984,5840727⟩,
  ⟨5637268,5832067⟩,
  ⟨5628754,5823614⟩,
  ⟨5620434,5815359⟩,
  ⟨5612298,5807292⟩,
  ⟨5604339,5799405⟩,
  ⟨5596548,5791689⟩,
  ⟨5588919,5784137⟩,
  ⟨5581444,5776742⟩,
  ⟨5574117,5769498⟩,
  ⟨5566933,5762397⟩,
  ⟨5559885,5755435⟩,
  ⟨5552969,5748606⟩,
  ⟨5546179,5741905⟩,
  ⟨5539510,5735327⟩,
  ⟨5532959,5728867⟩,
  ⟨5526521,5722521⟩,
  ⟨5520193,5716285⟩,
  ⟨5513969,5710155⟩,
  ⟨5507847,5704127⟩,
  ⟨5501824,5698199⟩,
  ⟨5495896,5692366⟩,
  ⟨5490060,5686625⟩,
  ⟨5484313,5680975⟩,
  ⟨5478653,5675411⟩,
  ⟨5473076,5669930⟩
]

theorem screenA101300Block00032_00064 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00032 screenA101300Boundary00064 screenA101300Rows00032_00064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 32 screenA101300Rows00032_00064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows00064_00096 : List CellEndpoint := [
  ⟨5467581,5664532⟩,
  ⟨5462164,5659212⟩,
  ⟨5456824,5653969⟩,
  ⟨5451558,5648800⟩,
  ⟨5446365,5643703⟩,
  ⟨5441241,5638677⟩,
  ⟨5436186,5633718⟩,
  ⟨5431197,5628826⟩,
  ⟨5426273,5623999⟩,
  ⟨5421411,5619234⟩,
  ⟨5416611,5614530⟩,
  ⟨5411870,5609886⟩,
  ⟨5407188,5605300⟩,
  ⟨5402562,5600770⟩,
  ⟨5397992,5596295⟩,
  ⟨5393475,5591874⟩,
  ⟨5389011,5587506⟩,
  ⟨5384599,5583188⟩,
  ⟨5380236,5578921⟩,
  ⟨5375923,5574702⟩,
  ⟨5371657,5570530⟩,
  ⟨5367439,5566405⟩,
  ⟨5363265,5562326⟩,
  ⟨5359137,5558290⟩,
  ⟨5355052,5554299⟩,
  ⟨5351010,5550349⟩,
  ⟨5347010,5546442⟩,
  ⟨5343051,5542574⟩,
  ⟨5339132,5538747⟩,
  ⟨5335252,5534959⟩,
  ⟨5331411,5531208⟩,
  ⟨5327607,5527495⟩
]

theorem screenA101300Block00064_00096 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00064 screenA101300Boundary00096 screenA101300Rows00064_00096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 64 screenA101300Rows00064_00096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows00096_00128 : List CellEndpoint := [
  ⟨5323840,5523819⟩,
  ⟨5320109,5520178⟩,
  ⟨5316414,5516572⟩,
  ⟨5312754,5513001⟩,
  ⟨5309127,5509464⟩,
  ⟨5305534,5505960⟩,
  ⟨5301974,5502488⟩,
  ⟨5298446,5499048⟩,
  ⟨5294950,5495639⟩,
  ⟨5291485,5492261⟩,
  ⟨5288050,5488913⟩,
  ⟨5284645,5485594⟩,
  ⟨5281269,5482305⟩,
  ⟨5277922,5479044⟩,
  ⟨5274604,5475811⟩,
  ⟨5271313,5472605⟩,
  ⟨5268050,5469426⟩,
  ⟨5264813,5466274⟩,
  ⟨5261603,5463149⟩,
  ⟨5258419,5460048⟩,
  ⟨5255261,5456973⟩,
  ⟨5252127,5453923⟩,
  ⟨5249018,5450897⟩,
  ⟨5245934,5447895⟩,
  ⟨5242874,5444917⟩,
  ⟨5239837,5441961⟩,
  ⟨5236823,5439029⟩,
  ⟨5233832,5436119⟩,
  ⟨5230863,5433231⟩,
  ⟨5227917,5430365⟩,
  ⟨5224992,5427521⟩,
  ⟨5222089,5424697⟩
]

theorem screenA101300Block00096_00128 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00096 screenA101300Boundary00128 screenA101300Rows00096_00128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 96 screenA101300Rows00096_00128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows00128_00160 : List CellEndpoint := [
  ⟨5219207,5421895⟩,
  ⟨5216345,5419112⟩,
  ⟨5213505,5416350⟩,
  ⟨5210684,5413608⟩,
  ⟨5207883,5410885⟩,
  ⟨5205102,5408182⟩,
  ⟨5202340,5405498⟩,
  ⟨5199597,5402832⟩,
  ⟨5196872,5400185⟩,
  ⟨5194167,5397556⟩,
  ⟨5191479,5394944⟩,
  ⟨5188810,5392351⟩,
  ⟨5186158,5389775⟩,
  ⟨5183524,5387216⟩,
  ⟨5180907,5384674⟩,
  ⟨5178307,5382149⟩,
  ⟨5175723,5379640⟩,
  ⟨5173157,5377148⟩,
  ⟨5170606,5374672⟩,
  ⟨5168072,5372211⟩,
  ⟨5165554,5369766⟩,
  ⟨5163051,5367337⟩,
  ⟨5160564,5364923⟩,
  ⟨5158092,5362524⟩,
  ⟨5155635,5360139⟩,
  ⟨5153194,5357769⟩,
  ⟨5150766,5355414⟩,
  ⟨5148354,5353073⟩,
  ⟨5145956,5350746⟩,
  ⟨5143572,5348433⟩,
  ⟨5141202,5346134⟩,
  ⟨5138846,5343849⟩
]

theorem screenA101300Block00128_00160 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00128 screenA101300Boundary00160 screenA101300Rows00128_00160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 128 screenA101300Rows00128_00160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows00160_00192 : List CellEndpoint := [
  ⟨5136503,5341577⟩,
  ⟨5134175,5339318⟩,
  ⟨5131859,5337072⟩,
  ⟨5129557,5334839⟩,
  ⟨5127267,5332619⟩,
  ⟨5124991,5330411⟩,
  ⟨5122727,5328216⟩,
  ⟨5120476,5326034⟩,
  ⟨5118237,5323863⟩,
  ⟨5116011,5321705⟩,
  ⟨5113797,5319559⟩,
  ⟨5111595,5317424⟩,
  ⟨5109404,5315301⟩,
  ⟨5107226,5313189⟩,
  ⟨5105059,5311089⟩,
  ⟨5102904,5309000⟩,
  ⟨5100759,5306923⟩,
  ⟨5098627,5304856⟩,
  ⟨5096505,5302800⟩,
  ⟨5094394,5300755⟩,
  ⟨5092294,5298721⟩,
  ⟨5090205,5296697⟩,
  ⟨5088127,5294684⟩,
  ⟨5086059,5292680⟩,
  ⟨5084002,5290688⟩,
  ⟨5081955,5288705⟩,
  ⟨5079918,5286732⟩,
  ⟨5077891,5284769⟩,
  ⟨5075874,5282816⟩,
  ⟨5073867,5280873⟩,
  ⟨5071870,5278939⟩,
  ⟨5069883,5277014⟩
]

theorem screenA101300Block00160_00192 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00160 screenA101300Boundary00192 screenA101300Rows00160_00192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 160 screenA101300Rows00160_00192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows00192_00224 : List CellEndpoint := [
  ⟨5067905,5275100⟩,
  ⟨5065937,5273194⟩,
  ⟨5063978,5271298⟩,
  ⟨5062028,5269410⟩,
  ⟨5060088,5267532⟩,
  ⟨5058157,5265663⟩,
  ⟨5056235,5263802⟩,
  ⟨5054322,5261950⟩,
  ⟨5052417,5260107⟩,
  ⟨5050522,5258273⟩,
  ⟨5048635,5256447⟩,
  ⟨5046757,5254629⟩,
  ⟨5044887,5252820⟩,
  ⟨5043026,5251019⟩,
  ⟨5041173,5249226⟩,
  ⟨5039328,5247442⟩,
  ⟨5037492,5245665⟩,
  ⟨5035664,5243897⟩,
  ⟨5033844,5242136⟩,
  ⟨5032032,5240383⟩,
  ⟨5030227,5238638⟩,
  ⟨5028431,5236900⟩,
  ⟨5026643,5235170⟩,
  ⟨5024862,5233448⟩,
  ⟨5023089,5231733⟩,
  ⟨5021323,5230025⟩,
  ⟨5019565,5228325⟩,
  ⟨5017814,5226632⟩,
  ⟨5016071,5224947⟩,
  ⟨5014335,5223268⟩,
  ⟨5012606,5221596⟩,
  ⟨5010884,5219932⟩
]

theorem screenA101300Block00192_00224 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00192 screenA101300Boundary00224 screenA101300Rows00192_00224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 192 screenA101300Rows00192_00224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows00224_00256 : List CellEndpoint := [
  ⟨5009170,5218274⟩,
  ⟨5007463,5216624⟩,
  ⟨5005762,5214980⟩,
  ⟨5004069,5213343⟩,
  ⟨5002382,5211713⟩,
  ⟨5000702,5210089⟩,
  ⟨4999029,5208472⟩,
  ⟨4997363,5206861⟩,
  ⟨4995703,5205257⟩,
  ⟨4994050,5203660⟩,
  ⟨4992404,5202069⟩,
  ⟨4990764,5200484⟩,
  ⟨4989130,5198905⟩,
  ⟨4987503,5197333⟩,
  ⟨4985882,5195767⟩,
  ⟨4984268,5194207⟩,
  ⟨4982659,5192653⟩,
  ⟨4981057,5191105⟩,
  ⟨4979461,5189563⟩,
  ⟨4977871,5188027⟩,
  ⟨4976287,5186496⟩,
  ⟨4974709,5184972⟩,
  ⟨4973137,5183454⟩,
  ⟨4971571,5181941⟩,
  ⟨4970011,5180434⟩,
  ⟨4968456,5178932⟩,
  ⟨4966908,5177437⟩,
  ⟨4965365,5175946⟩,
  ⟨4963827,5174462⟩,
  ⟨4962295,5172982⟩,
  ⟨4960769,5171509⟩,
  ⟨4959249,5170040⟩
]

theorem screenA101300Block00224_00256 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00224 screenA101300Boundary00256 screenA101300Rows00224_00256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 224 screenA101300Rows00224_00256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows00256_00288 : List CellEndpoint := [
  ⟨4957734,5168577⟩,
  ⟨4956224,5167120⟩,
  ⟨4954720,5165667⟩,
  ⟨4953221,5164220⟩,
  ⟨4951727,5162778⟩,
  ⟨4950239,5161341⟩,
  ⟨4948756,5159909⟩,
  ⟨4947278,5158483⟩,
  ⟨4945806,5157061⟩,
  ⟨4944338,5155645⟩,
  ⟨4942876,5154233⟩,
  ⟨4941419,5152826⟩,
  ⟨4939966,5151425⟩,
  ⟨4938519,5150028⟩,
  ⟨4937077,5148636⟩,
  ⟨4935640,5147248⟩,
  ⟨4934207,5145866⟩,
  ⟨4932779,5144488⟩,
  ⟨4931357,5143115⟩,
  ⟨4929939,5141747⟩,
  ⟨4928525,5140383⟩,
  ⟨4927117,5139024⟩,
  ⟨4925713,5137669⟩,
  ⟨4924314,5136319⟩,
  ⟨4922919,5134973⟩,
  ⟨4921529,5133632⟩,
  ⟨4920144,5132296⟩,
  ⟨4918763,5130963⟩,
  ⟨4917386,5129635⟩,
  ⟨4916014,5128312⟩,
  ⟨4914647,5126993⟩,
  ⟨4913284,5125678⟩
]

theorem screenA101300Block00256_00288 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00256 screenA101300Boundary00288 screenA101300Rows00256_00288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 256 screenA101300Rows00256_00288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows00288_00320 : List CellEndpoint := [
  ⟨4911925,5124367⟩,
  ⟨4910570,5123060⟩,
  ⟨4909220,5121758⟩,
  ⟨4907874,5120460⟩,
  ⟨4906533,5119166⟩,
  ⟨4905196,5117876⟩,
  ⟨4903862,5116591⟩,
  ⟨4902534,5115309⟩,
  ⟨4901209,5114031⟩,
  ⟨4899888,5112758⟩,
  ⟨4898571,5111488⟩,
  ⟨4897259,5110222⟩,
  ⟨4895951,5108961⟩,
  ⟨4894646,5107703⟩,
  ⟨4893346,5106449⟩,
  ⟨4892049,5105199⟩,
  ⟨4890757,5103953⟩,
  ⟨4889468,5102710⟩,
  ⟨4888183,5101472⟩,
  ⟨4886902,5100237⟩,
  ⟨4885625,5099005⟩,
  ⟨4884352,5097778⟩,
  ⟨4883083,5096554⟩,
  ⟨4881817,5095334⟩,
  ⟨4880555,5094118⟩,
  ⟨4879297,5092905⟩,
  ⟨4878042,5091696⟩,
  ⟨4876791,5090490⟩,
  ⟨4875544,5089288⟩,
  ⟨4874301,5088090⟩,
  ⟨4873061,5086894⟩,
  ⟨4871825,5085703⟩
]

theorem screenA101300Block00288_00320 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00288 screenA101300Boundary00320 screenA101300Rows00288_00320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 288 screenA101300Rows00288_00320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows00320_00352 : List CellEndpoint := [
  ⟨4870592,5084515⟩,
  ⟨4869363,5083330⟩,
  ⟨4868137,5082149⟩,
  ⟨4866915,5080971⟩,
  ⟨4865696,5079797⟩,
  ⟨4864481,5078626⟩,
  ⟨4863269,5077458⟩,
  ⟨4862061,5076294⟩,
  ⟨4860856,5075133⟩,
  ⟨4859654,5073975⟩,
  ⟨4858456,5072820⟩,
  ⟨4857261,5071669⟩,
  ⟨4856069,5070521⟩,
  ⟨4854881,5069376⟩,
  ⟨4853696,5068235⟩,
  ⟨4852514,5067096⟩,
  ⟨4851336,5065961⟩,
  ⟨4850161,5064829⟩,
  ⟨4848989,5063700⟩,
  ⟨4847820,5062574⟩,
  ⟨4846654,5061451⟩,
  ⟨4845491,5060331⟩,
  ⟨4844332,5059215⟩,
  ⟨4843176,5058101⟩,
  ⟨4842023,5056990⟩,
  ⟨4840873,5055883⟩,
  ⟨4839726,5054778⟩,
  ⟨4838582,5053676⟩,
  ⟨4837441,5052577⟩,
  ⟨4836303,5051481⟩,
  ⟨4835168,5050388⟩,
  ⟨4834036,5049298⟩
]

theorem screenA101300Block00320_00352 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00320 screenA101300Boundary00352 screenA101300Rows00320_00352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 320 screenA101300Rows00320_00352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows00352_00384 : List CellEndpoint := [
  ⟨4832907,5048211⟩,
  ⟨4831781,5047127⟩,
  ⟨4830658,5046045⟩,
  ⟨4829538,5044967⟩,
  ⟨4828420,5043891⟩,
  ⟨4827306,5042818⟩,
  ⟨4826194,5041748⟩,
  ⟨4825086,5040680⟩,
  ⟨4823980,5039616⟩,
  ⟨4822877,5038554⟩,
  ⟨4821777,5037495⟩,
  ⟨4820679,5036438⟩,
  ⟨4819585,5035384⟩,
  ⟨4818493,5034333⟩,
  ⟨4817404,5033285⟩,
  ⟨4816317,5032239⟩,
  ⟨4815234,5031196⟩,
  ⟨4814153,5030155⟩,
  ⟨4813075,5029118⟩,
  ⟨4811999,5028082⟩,
  ⟨4810926,5027050⟩,
  ⟨4809856,5026019⟩,
  ⟨4808788,5024992⟩,
  ⟨4807723,5023967⟩,
  ⟨4806661,5022944⟩,
  ⟨4805601,5021924⟩,
  ⟨4804544,5020907⟩,
  ⟨4803489,5019892⟩,
  ⟨4802437,5018880⟩,
  ⟨4801388,5017870⟩,
  ⟨4800341,5016862⟩,
  ⟨4799296,5015857⟩
]

theorem screenA101300Block00352_00384 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00352 screenA101300Boundary00384 screenA101300Rows00352_00384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 352 screenA101300Rows00352_00384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows00384_00416 : List CellEndpoint := [
  ⟨4798254,5014854⟩,
  ⟨4797215,5013854⟩,
  ⟨4796178,5012856⟩,
  ⟨4795143,5011861⟩,
  ⟨4794111,5010868⟩,
  ⟨4793082,5009877⟩,
  ⟨4792054,5008889⟩,
  ⟨4791030,5007903⟩,
  ⟨4790007,5006919⟩,
  ⟨4788987,5005938⟩,
  ⟨4787970,5004959⟩,
  ⟨4786955,5003982⟩,
  ⟨4785942,5003008⟩,
  ⟨4784931,5002036⟩,
  ⟨4783923,5001066⟩,
  ⟨4782917,5000099⟩,
  ⟨4781914,4999133⟩,
  ⟨4780913,4998170⟩,
  ⟨4779914,4997209⟩,
  ⟨4778917,4996251⟩,
  ⟨4777923,4995294⟩,
  ⟨4776931,4994340⟩,
  ⟨4775941,4993388⟩,
  ⟨4774953,4992438⟩,
  ⟨4773968,4991490⟩,
  ⟨4772985,4990545⟩,
  ⟨4772004,4989601⟩,
  ⟨4771025,4988660⟩,
  ⟨4770048,4987721⟩,
  ⟨4769074,4986784⟩,
  ⟨4768102,4985849⟩,
  ⟨4767132,4984916⟩
]

theorem screenA101300Block00384_00416 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00384 screenA101300Boundary00416 screenA101300Rows00384_00416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 384 screenA101300Rows00384_00416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows00416_00448 : List CellEndpoint := [
  ⟨4766164,4983985⟩,
  ⟨4765198,4983057⟩,
  ⟨4764234,4982130⟩,
  ⟨4763273,4981205⟩,
  ⟨4762313,4980283⟩,
  ⟨4761356,4979362⟩,
  ⟨4760401,4978444⟩,
  ⟨4759448,4977527⟩,
  ⟨4758497,4976613⟩,
  ⟨4757547,4975700⟩,
  ⟨4756600,4974790⟩,
  ⟨4755656,4973882⟩,
  ⟨4754713,4972975⟩,
  ⟨4753772,4972070⟩,
  ⟨4752833,4971168⟩,
  ⟨4751896,4970267⟩,
  ⟨4750961,4969368⟩,
  ⟨4750028,4968472⟩,
  ⟨4749097,4967577⟩,
  ⟨4748168,4966684⟩,
  ⟨4747241,4965793⟩,
  ⟨4746316,4964904⟩,
  ⟨4745393,4964016⟩,
  ⟨4744472,4963131⟩,
  ⟨4743553,4962247⟩,
  ⟨4742636,4961366⟩,
  ⟨4741720,4960486⟩,
  ⟨4740807,4959608⟩,
  ⟨4739895,4958732⟩,
  ⟨4738985,4957857⟩,
  ⟨4738078,4956985⟩,
  ⟨4737172,4956114⟩
]

theorem screenA101300Block00416_00448 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00416 screenA101300Boundary00448 screenA101300Rows00416_00448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 416 screenA101300Rows00416_00448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows00448_00480 : List CellEndpoint := [
  ⟨4736267,4955245⟩,
  ⟨4735365,4954378⟩,
  ⟨4734465,4953513⟩,
  ⟨4733566,4952649⟩,
  ⟨4732669,4951788⟩,
  ⟨4731774,4950928⟩,
  ⟨4730881,4950069⟩,
  ⟨4729990,4949213⟩,
  ⟨4729101,4948358⟩,
  ⟨4728213,4947505⟩,
  ⟨4727327,4946654⟩,
  ⟨4726443,4945804⟩,
  ⟨4725560,4944956⟩,
  ⟨4724680,4944110⟩,
  ⟨4723801,4943266⟩,
  ⟨4722924,4942423⟩,
  ⟨4722048,4941582⟩,
  ⟨4721174,4940743⟩,
  ⟨4720303,4939905⟩,
  ⟨4719432,4939069⟩,
  ⟨4718564,4938234⟩,
  ⟨4717697,4937402⟩,
  ⟨4716832,4936571⟩,
  ⟨4715968,4935741⟩,
  ⟨4715107,4934913⟩,
  ⟨4714246,4934087⟩,
  ⟨4713388,4933263⟩,
  ⟨4712531,4932440⟩,
  ⟨4711676,4931618⟩,
  ⟨4710823,4930798⟩,
  ⟨4709971,4929980⟩,
  ⟨4709121,4929164⟩
]

theorem screenA101300Block00448_00480 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00448 screenA101300Boundary00480 screenA101300Rows00448_00480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 448 screenA101300Rows00448_00480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows00480_00512 : List CellEndpoint := [
  ⟨4708272,4928349⟩,
  ⟨4707425,4927535⟩,
  ⟨4706580,4926723⟩,
  ⟨4705736,4925913⟩,
  ⟨4704894,4925104⟩,
  ⟨4704054,4924297⟩,
  ⟨4703215,4923491⟩,
  ⟨4702377,4922687⟩,
  ⟨4701542,4921884⟩,
  ⟨4700707,4921083⟩,
  ⟨4699875,4920284⟩,
  ⟨4699044,4919486⟩,
  ⟨4698214,4918689⟩,
  ⟨4697386,4917894⟩,
  ⟨4696560,4917100⟩,
  ⟨4695735,4916308⟩,
  ⟨4694912,4915518⟩,
  ⟨4694090,4914728⟩,
  ⟨4693269,4913941⟩,
  ⟨4692450,4913154⟩,
  ⟨4691633,4912370⟩,
  ⟨4690817,4911586⟩,
  ⟨4690003,4910805⟩,
  ⟨4689190,4910024⟩,
  ⟨4688379,4909245⟩,
  ⟨4687569,4908468⟩,
  ⟨4686761,4907691⟩,
  ⟨4685954,4906917⟩,
  ⟨4685148,4906143⟩,
  ⟨4684344,4905371⟩,
  ⟨4683541,4904601⟩,
  ⟨4682740,4903832⟩
]

theorem screenA101300Block00480_00512 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00480 screenA101300Boundary00512 screenA101300Rows00480_00512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 480 screenA101300Rows00480_00512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows00000_00064 : List CellEndpoint := screenA101300Rows00000_00032++screenA101300Rows00032_00064
theorem screenA101300Block00000_00064 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00000 screenA101300Boundary00064 screenA101300Rows00000_00064 :=
  screenA101300Block00000_00032.append screenA101300Block00032_00064

def screenA101300Rows00064_00128 : List CellEndpoint := screenA101300Rows00064_00096++screenA101300Rows00096_00128
theorem screenA101300Block00064_00128 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00064 screenA101300Boundary00128 screenA101300Rows00064_00128 :=
  screenA101300Block00064_00096.append screenA101300Block00096_00128

def screenA101300Rows00000_00128 : List CellEndpoint := screenA101300Rows00000_00064++screenA101300Rows00064_00128
theorem screenA101300Block00000_00128 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00000 screenA101300Boundary00128 screenA101300Rows00000_00128 :=
  screenA101300Block00000_00064.append screenA101300Block00064_00128

def screenA101300Rows00128_00192 : List CellEndpoint := screenA101300Rows00128_00160++screenA101300Rows00160_00192
theorem screenA101300Block00128_00192 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00128 screenA101300Boundary00192 screenA101300Rows00128_00192 :=
  screenA101300Block00128_00160.append screenA101300Block00160_00192

def screenA101300Rows00192_00256 : List CellEndpoint := screenA101300Rows00192_00224++screenA101300Rows00224_00256
theorem screenA101300Block00192_00256 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00192 screenA101300Boundary00256 screenA101300Rows00192_00256 :=
  screenA101300Block00192_00224.append screenA101300Block00224_00256

def screenA101300Rows00128_00256 : List CellEndpoint := screenA101300Rows00128_00192++screenA101300Rows00192_00256
theorem screenA101300Block00128_00256 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00128 screenA101300Boundary00256 screenA101300Rows00128_00256 :=
  screenA101300Block00128_00192.append screenA101300Block00192_00256

def screenA101300Rows00000_00256 : List CellEndpoint := screenA101300Rows00000_00128++screenA101300Rows00128_00256
theorem screenA101300Block00000_00256 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00000 screenA101300Boundary00256 screenA101300Rows00000_00256 :=
  screenA101300Block00000_00128.append screenA101300Block00128_00256

def screenA101300Rows00256_00320 : List CellEndpoint := screenA101300Rows00256_00288++screenA101300Rows00288_00320
theorem screenA101300Block00256_00320 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00256 screenA101300Boundary00320 screenA101300Rows00256_00320 :=
  screenA101300Block00256_00288.append screenA101300Block00288_00320

def screenA101300Rows00320_00384 : List CellEndpoint := screenA101300Rows00320_00352++screenA101300Rows00352_00384
theorem screenA101300Block00320_00384 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00320 screenA101300Boundary00384 screenA101300Rows00320_00384 :=
  screenA101300Block00320_00352.append screenA101300Block00352_00384

def screenA101300Rows00256_00384 : List CellEndpoint := screenA101300Rows00256_00320++screenA101300Rows00320_00384
theorem screenA101300Block00256_00384 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00256 screenA101300Boundary00384 screenA101300Rows00256_00384 :=
  screenA101300Block00256_00320.append screenA101300Block00320_00384

def screenA101300Rows00384_00448 : List CellEndpoint := screenA101300Rows00384_00416++screenA101300Rows00416_00448
theorem screenA101300Block00384_00448 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00384 screenA101300Boundary00448 screenA101300Rows00384_00448 :=
  screenA101300Block00384_00416.append screenA101300Block00416_00448

def screenA101300Rows00448_00512 : List CellEndpoint := screenA101300Rows00448_00480++screenA101300Rows00480_00512
theorem screenA101300Block00448_00512 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00448 screenA101300Boundary00512 screenA101300Rows00448_00512 :=
  screenA101300Block00448_00480.append screenA101300Block00480_00512

def screenA101300Rows00384_00512 : List CellEndpoint := screenA101300Rows00384_00448++screenA101300Rows00448_00512
theorem screenA101300Block00384_00512 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00384 screenA101300Boundary00512 screenA101300Rows00384_00512 :=
  screenA101300Block00384_00448.append screenA101300Block00448_00512

def screenA101300Rows00256_00512 : List CellEndpoint := screenA101300Rows00256_00384++screenA101300Rows00384_00512
theorem screenA101300Block00256_00512 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00256 screenA101300Boundary00512 screenA101300Rows00256_00512 :=
  screenA101300Block00256_00384.append screenA101300Block00384_00512

def screenA101300Rows00000_00512 : List CellEndpoint := screenA101300Rows00000_00256++screenA101300Rows00256_00512
theorem screenA101300Block00000_00512 : GridCertificateBlock screenA101300Parameters screenA101300Boundary00000 screenA101300Boundary00512 screenA101300Rows00000_00512 :=
  screenA101300Block00000_00256.append screenA101300Block00256_00512

end V8.RealModel.ScreenGrid
