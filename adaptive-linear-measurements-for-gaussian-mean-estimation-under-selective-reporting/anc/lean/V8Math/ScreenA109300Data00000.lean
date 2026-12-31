import V8Math.ScreenA109300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA109300Rows00000_00032 : List CellEndpoint := [
  ⟨6806527,8000000⟩,
  ⟨6604103,6962930⟩,
  ⟨6482886,6765003⟩,
  ⟨6395548,6646600⟩,
  ⟨6327010,6561350⟩,
  ⟨6270480,6494487⟩,
  ⟨6222301,6439363⟩,
  ⟨6180278,6392401⟩,
  ⟨6142983,6351453⟩,
  ⟨6109438,6315123⟩,
  ⟨6078941,6282456⟩,
  ⟨6050972,6252763⟩,
  ⟨6025133,6225539⟩,
  ⟨6001116,6200394⟩,
  ⟨5978674,6177026⟩,
  ⟨5957609,6155195⟩,
  ⟨5937756,6134707⟩,
  ⟨5918981,6115402⟩,
  ⟨5901168,6097147⟩,
  ⟨5884222,6079831⟩,
  ⟨5868060,6063360⟩,
  ⟨5852611,6047653⟩,
  ⟨5837812,6032641⟩,
  ⟨5823610,6018263⟩,
  ⟨5809957,6004467⟩,
  ⟨5796810,5991205⟩,
  ⟨5784133,5978437⟩,
  ⟨5771892,5966127⟩,
  ⟨5760058,5954241⟩,
  ⟨5748602,5942751⟩,
  ⟨5737502,5931631⟩,
  ⟨5726735,5920856⟩
]

theorem screenA109300Block00000_00032 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00000 screenA109300Boundary00032 screenA109300Rows00000_00032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 0 screenA109300Rows00000_00032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows00032_00064 : List CellEndpoint := [
  ⟨5716281,5910406⟩,
  ⟨5706121,5900261⟩,
  ⟨5696240,5890402⟩,
  ⟨5686621,5880815⟩,
  ⟨5677252,5871483⟩,
  ⟨5668118,5862393⟩,
  ⟨5659208,5853533⟩,
  ⟨5650511,5844891⟩,
  ⟨5642016,5836456⟩,
  ⟨5633714,5828219⟩,
  ⟨5625597,5820169⟩,
  ⟨5617656,5812298⟩,
  ⟨5609882,5804598⟩,
  ⟨5602270,5797063⟩,
  ⟨5594812,5789683⟩,
  ⟨5587502,5782454⟩,
  ⟨5580334,5775369⟩,
  ⟨5573302,5768422⟩,
  ⟨5566401,5761607⟩,
  ⟨5559627,5754920⟩,
  ⟨5552974,5748356⟩,
  ⟨5546438,5741910⟩,
  ⟨5540014,5735578⟩,
  ⟨5533700,5729355⟩,
  ⟨5527491,5723238⟩,
  ⟨5521384,5717224⟩,
  ⟨5515374,5711308⟩,
  ⟨5509460,5705488⟩,
  ⟨5503637,5699760⟩,
  ⟨5497904,5694122⟩,
  ⟨5492257,5688570⟩,
  ⟨5486693,5683102⟩
]

theorem screenA109300Block00032_00064 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00032 screenA109300Boundary00064 screenA109300Rows00032_00064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 32 screenA109300Rows00032_00064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows00064_00096 : List CellEndpoint := [
  ⟨5481211,5677715⟩,
  ⟨5475807,5672407⟩,
  ⟨5470479,5667175⟩,
  ⟨5465226,5662018⟩,
  ⟨5460044,5656932⟩,
  ⟨5454933,5651917⟩,
  ⟨5449890,5646969⟩,
  ⟨5444913,5642088⟩,
  ⟨5440000,5637272⟩,
  ⟨5435150,5632517⟩,
  ⟨5430361,5627824⟩,
  ⟨5425632,5623190⟩,
  ⟨5420961,5618614⟩,
  ⟨5416346,5614095⟩,
  ⟨5411787,5609630⟩,
  ⟨5407281,5605219⟩,
  ⟨5402828,5600860⟩,
  ⟨5398426,5596552⟩,
  ⟨5394074,5592294⟩,
  ⟨5389771,5588085⟩,
  ⟨5385516,5583923⟩,
  ⟨5381307,5579807⟩,
  ⟨5377144,5575737⟩,
  ⟨5373026,5571711⟩,
  ⟨5368951,5567728⟩,
  ⟨5364919,5563788⟩,
  ⟨5360928,5559889⟩,
  ⟨5356979,5556031⟩,
  ⟨5353069,5552212⟩,
  ⟨5349199,5548432⟩,
  ⟨5345367,5544690⟩,
  ⟨5341573,5540986⟩
]

theorem screenA109300Block00064_00096 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00064 screenA109300Boundary00096 screenA109300Rows00064_00096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 64 screenA109300Rows00064_00096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows00096_00128 : List CellEndpoint := [
  ⟨5337815,5537318⟩,
  ⟨5334094,5533686⟩,
  ⟨5330407,5530088⟩,
  ⟨5326756,5526525⟩,
  ⟨5323139,5522996⟩,
  ⟨5319555,5519500⟩,
  ⟨5316003,5516036⟩,
  ⟨5312484,5512604⟩,
  ⟨5308996,5509203⟩,
  ⟨5305540,5505833⟩,
  ⟨5302113,5502493⟩,
  ⟨5298717,5499182⟩,
  ⟨5295349,5495900⟩,
  ⟨5292011,5492647⟩,
  ⟨5288701,5489421⟩,
  ⟨5285418,5486223⟩,
  ⟨5282163,5483052⟩,
  ⟨5278935,5479907⟩,
  ⟨5275733,5476789⟩,
  ⟨5272557,5473696⟩,
  ⟨5269406,5470628⟩,
  ⟨5266281,5467585⟩,
  ⟨5263180,5464566⟩,
  ⟨5260103,5461571⟩,
  ⟨5257051,5458600⟩,
  ⟨5254021,5455651⟩,
  ⟨5251015,5452726⟩,
  ⟨5248032,5449823⟩,
  ⟨5245071,5446942⟩,
  ⟨5242132,5444083⟩,
  ⟨5239215,5441245⟩,
  ⟨5236319,5438428⟩
]

theorem screenA109300Block00096_00128 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00096 screenA109300Boundary00128 screenA109300Rows00096_00128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 96 screenA109300Rows00096_00128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows00128_00160 : List CellEndpoint := [
  ⟨5233444,5435632⟩,
  ⟨5230590,5432857⟩,
  ⟨5227756,5430101⟩,
  ⟨5224943,5427365⟩,
  ⟨5222149,5424649⟩,
  ⟨5219375,5421952⟩,
  ⟨5216620,5419274⟩,
  ⟨5213884,5416615⟩,
  ⟨5211167,5413974⟩,
  ⟨5208468,5411351⟩,
  ⟨5205787,5408747⟩,
  ⟨5203125,5406159⟩,
  ⟨5200480,5403589⟩,
  ⟨5197852,5401037⟩,
  ⟨5195242,5398501⟩,
  ⟨5192649,5395982⟩,
  ⟨5190072,5393479⟩,
  ⟨5187512,5390993⟩,
  ⟨5184968,5388523⟩,
  ⟨5182441,5386068⟩,
  ⟨5179929,5383629⟩,
  ⟨5177433,5381206⟩,
  ⟨5174952,5378797⟩,
  ⟨5172487,5376404⟩,
  ⟨5170036,5374025⟩,
  ⟨5167601,5371661⟩,
  ⟨5165180,5369312⟩,
  ⟨5162774,5366977⟩,
  ⟨5160382,5364655⟩,
  ⟨5158004,5362348⟩,
  ⟨5155641,5360055⟩,
  ⟨5153291,5357775⟩
]

theorem screenA109300Block00128_00160 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00128 screenA109300Boundary00160 screenA109300Rows00128_00160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 128 screenA109300Rows00128_00160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows00160_00192 : List CellEndpoint := [
  ⟨5150954,5355508⟩,
  ⟨5148632,5353255⟩,
  ⟨5146322,5351014⟩,
  ⟨5144026,5348787⟩,
  ⟨5141743,5346572⟩,
  ⟨5139472,5344370⟩,
  ⟨5137215,5342181⟩,
  ⟨5134969,5340003⟩,
  ⟨5132737,5337838⟩,
  ⟨5130516,5335685⟩,
  ⟨5128308,5333544⟩,
  ⟨5126111,5331415⟩,
  ⟨5123927,5329297⟩,
  ⟨5121754,5327191⟩,
  ⟨5119593,5325096⟩,
  ⟨5117443,5323012⟩,
  ⟨5115305,5320939⟩,
  ⟨5113178,5318878⟩,
  ⟨5111062,5316827⟩,
  ⟨5108957,5314787⟩,
  ⟨5106862,5312758⟩,
  ⟨5104779,5310739⟩,
  ⟨5102706,5308731⟩,
  ⟨5100644,5306732⟩,
  ⟨5098592,5304745⟩,
  ⟨5096550,5302767⟩,
  ⟨5094519,5300799⟩,
  ⟨5092498,5298841⟩,
  ⟨5090486,5296893⟩,
  ⟨5088485,5294954⟩,
  ⟨5086493,5293025⟩,
  ⟨5084511,5291106⟩
]

theorem screenA109300Block00160_00192 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00160 screenA109300Boundary00192 screenA109300Rows00160_00192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 160 screenA109300Rows00160_00192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows00192_00224 : List CellEndpoint := [
  ⟨5082538,5289195⟩,
  ⟨5080575,5287295⟩,
  ⟨5078622,5285403⟩,
  ⟨5076678,5283520⟩,
  ⟨5074742,5281647⟩,
  ⟨5072816,5279782⟩,
  ⟨5070900,5277926⟩,
  ⟨5068992,5276079⟩,
  ⟨5067092,5274241⟩,
  ⟨5065202,5272411⟩,
  ⟨5063320,5270589⟩,
  ⟨5061447,5268777⟩,
  ⟨5059582,5266972⟩,
  ⟨5057726,5265175⟩,
  ⟨5055879,5263387⟩,
  ⟨5054039,5261607⟩,
  ⟨5052208,5259835⟩,
  ⟨5050384,5258071⟩,
  ⟨5048569,5256315⟩,
  ⟨5046762,5254566⟩,
  ⟨5044963,5252825⟩,
  ⟨5043171,5251092⟩,
  ⟨5041388,5249367⟩,
  ⟨5039612,5247649⟩,
  ⟨5037843,5245938⟩,
  ⟨5036083,5244235⟩,
  ⟨5034329,5242539⟩,
  ⟨5032583,5240850⟩,
  ⟨5030845,5239169⟩,
  ⟨5029114,5237495⟩,
  ⟨5027390,5235827⟩,
  ⟨5025673,5234167⟩
]

theorem screenA109300Block00192_00224 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00192 screenA109300Boundary00224 screenA109300Rows00192_00224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 192 screenA109300Rows00192_00224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows00224_00256 : List CellEndpoint := [
  ⟨5023963,5232514⟩,
  ⟨5022260,5230867⟩,
  ⟨5020564,5229228⟩,
  ⟨5018876,5227595⟩,
  ⟨5017194,5225969⟩,
  ⟨5015519,5224349⟩,
  ⟨5013850,5222736⟩,
  ⟨5012189,5221130⟩,
  ⟨5010533,5219530⟩,
  ⟨5008885,5217937⟩,
  ⟨5007243,5216349⟩,
  ⟨5005608,5214769⟩,
  ⟨5003978,5213194⟩,
  ⟨5002356,5211626⟩,
  ⟨5000739,5210064⟩,
  ⟨4999129,5208508⟩,
  ⟨4997525,5206958⟩,
  ⟨4995928,5205414⟩,
  ⟨4994336,5203876⟩,
  ⟨4992751,5202344⟩,
  ⟨4991171,5200817⟩,
  ⟨4989597,5199297⟩,
  ⟨4988030,5197782⟩,
  ⟨4986468,5196274⟩,
  ⟨4984912,5194770⟩,
  ⟨4983362,5193273⟩,
  ⟨4981818,5191781⟩,
  ⟨4980279,5190295⟩,
  ⟨4978746,5188814⟩,
  ⟨4977218,5187338⟩,
  ⟨4975696,5185868⟩,
  ⟨4974180,5184404⟩
]

theorem screenA109300Block00224_00256 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00224 screenA109300Boundary00256 screenA109300Rows00224_00256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 224 screenA109300Rows00224_00256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows00256_00288 : List CellEndpoint := [
  ⟨4972669,5182945⟩,
  ⟨4971164,5181491⟩,
  ⟨4969664,5180042⟩,
  ⟨4968169,5178599⟩,
  ⟨4966680,5177160⟩,
  ⟨4965196,5175727⟩,
  ⟨4963717,5174299⟩,
  ⟨4962243,5172876⟩,
  ⟨4960775,5171458⟩,
  ⟨4959312,5170046⟩,
  ⟨4957853,5168638⟩,
  ⟨4956400,5167235⟩,
  ⟨4954952,5165837⟩,
  ⟨4953509,5164443⟩,
  ⟨4952071,5163055⟩,
  ⟨4950637,5161671⟩,
  ⟨4949209,5160292⟩,
  ⟨4947785,5158918⟩,
  ⟨4946366,5157549⟩,
  ⟨4944952,5156184⟩,
  ⟨4943543,5154824⟩,
  ⟨4942139,5153468⟩,
  ⟨4940739,5152117⟩,
  ⟨4939343,5150770⟩,
  ⟨4937953,5149428⟩,
  ⟨4936567,5148091⟩,
  ⟨4935185,5146758⟩,
  ⟨4933808,5145429⟩,
  ⟨4932436,5144104⟩,
  ⟨4931067,5142784⟩,
  ⟨4929704,5141469⟩,
  ⟨4928345,5140157⟩
]

theorem screenA109300Block00256_00288 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00256 screenA109300Boundary00288 screenA109300Rows00256_00288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 256 screenA109300Rows00256_00288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows00288_00320 : List CellEndpoint := [
  ⟨4926990,5138850⟩,
  ⟨4925639,5137547⟩,
  ⟨4924293,5136248⟩,
  ⟨4922951,5134953⟩,
  ⟨4921613,5133663⟩,
  ⟨4920280,5132376⟩,
  ⟨4918950,5131094⟩,
  ⟨4917625,5129816⟩,
  ⟨4916304,5128542⟩,
  ⟨4914987,5127271⟩,
  ⟨4913674,5126005⟩,
  ⟨4912366,5124743⟩,
  ⟨4911061,5123484⟩,
  ⟨4909760,5122230⟩,
  ⟨4908464,5120979⟩,
  ⟨4907171,5119733⟩,
  ⟨4905882,5118490⟩,
  ⟨4904597,5117250⟩,
  ⟨4903316,5116015⟩,
  ⟨4902039,5114784⟩,
  ⟨4900765,5113556⟩,
  ⟨4899496,5112331⟩,
  ⟨4898230,5111111⟩,
  ⟨4896968,5109894⟩,
  ⟨4895710,5108681⟩,
  ⟨4894455,5107471⟩,
  ⟨4893204,5106265⟩,
  ⟨4891957,5105063⟩,
  ⟨4890713,5103864⟩,
  ⟨4889474,5102669⟩,
  ⟨4888237,5101477⟩,
  ⟨4887004,5100289⟩
]

theorem screenA109300Block00288_00320 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00288 screenA109300Boundary00320 screenA109300Rows00288_00320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 288 screenA109300Rows00288_00320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows00320_00352 : List CellEndpoint := [
  ⟨4885775,5099104⟩,
  ⟨4884550,5097922⟩,
  ⟨4883327,5096744⟩,
  ⟨4882109,5095570⟩,
  ⟨4880894,5094398⟩,
  ⟨4879682,5093230⟩,
  ⟨4878474,5092066⟩,
  ⟨4877269,5090905⟩,
  ⟨4876067,5089747⟩,
  ⟨4874869,5088592⟩,
  ⟨4873674,5087441⟩,
  ⟨4872483,5086292⟩,
  ⟨4871295,5085148⟩,
  ⟨4870110,5084006⟩,
  ⟨4868928,5082867⟩,
  ⟨4867750,5081732⟩,
  ⟨4866575,5080600⟩,
  ⟨4865403,5079471⟩,
  ⟨4864235,5078345⟩,
  ⟨4863069,5077222⟩,
  ⟨4861907,5076102⟩,
  ⟨4860748,5074985⟩,
  ⟨4859592,5073871⟩,
  ⟨4858439,5072761⟩,
  ⟨4857289,5071653⟩,
  ⟨4856142,5070548⟩,
  ⟨4854999,5069447⟩,
  ⟨4853858,5068348⟩,
  ⟨4852720,5067252⟩,
  ⟨4851586,5066159⟩,
  ⟨4850454,5065069⟩,
  ⟨4849326,5063982⟩
]

theorem screenA109300Block00320_00352 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00320 screenA109300Boundary00352 screenA109300Rows00320_00352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 320 screenA109300Rows00320_00352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows00352_00384 : List CellEndpoint := [
  ⟨4848200,5062898⟩,
  ⟨4847077,5061816⟩,
  ⟨4845957,5060738⟩,
  ⟨4844840,5059662⟩,
  ⟨4843726,5058589⟩,
  ⟨4842615,5057519⟩,
  ⟨4841507,5056452⟩,
  ⟨4840402,5055387⟩,
  ⟨4839299,5054326⟩,
  ⟨4838199,5053267⟩,
  ⟨4837102,5052210⟩,
  ⟨4836008,5051157⟩,
  ⟨4834917,5050106⟩,
  ⟨4833828,5049057⟩,
  ⟨4832742,5048012⟩,
  ⟨4831659,5046969⟩,
  ⟨4830579,5045929⟩,
  ⟨4829501,5044891⟩,
  ⟨4828426,5043856⟩,
  ⟨4827354,5042823⟩,
  ⟨4826284,5041794⟩,
  ⟨4825217,5040766⟩,
  ⟨4824152,5039742⟩,
  ⟨4823090,5038719⟩,
  ⟨4822031,5037700⟩,
  ⟨4820975,5036683⟩,
  ⟨4819921,5035668⟩,
  ⟨4818869,5034656⟩,
  ⟨4817820,5033646⟩,
  ⟨4816774,5032639⟩,
  ⟨4815730,5031634⟩,
  ⟨4814688,5030632⟩
]

theorem screenA109300Block00352_00384 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00352 screenA109300Boundary00384 screenA109300Rows00352_00384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 352 screenA109300Rows00352_00384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows00384_00416 : List CellEndpoint := [
  ⟨4813650,5029632⟩,
  ⟨4812613,5028634⟩,
  ⟨4811579,5027639⟩,
  ⟨4810548,5026647⟩,
  ⟨4809519,5025656⟩,
  ⟨4808492,5024668⟩,
  ⟨4807468,5023683⟩,
  ⟨4806446,5022700⟩,
  ⟨4805427,5021719⟩,
  ⟨4804410,5020740⟩,
  ⟨4803396,5019764⟩,
  ⟨4802383,5018790⟩,
  ⟨4801374,5017818⟩,
  ⟨4800366,5016849⟩,
  ⟨4799361,5015881⟩,
  ⟨4798358,5014917⟩,
  ⟨4797358,5013954⟩,
  ⟨4796359,5012994⟩,
  ⟨4795364,5012035⟩,
  ⟨4794370,5011079⟩,
  ⟨4793378,5010126⟩,
  ⟨4792389,5009174⟩,
  ⟨4791402,5008224⟩,
  ⟨4790418,5007277⟩,
  ⟨4789435,5006332⟩,
  ⟨4788455,5005389⟩,
  ⟨4787477,5004448⟩,
  ⟨4786501,5003510⟩,
  ⟨4785528,5002573⟩,
  ⟨4784556,5001639⟩,
  ⟨4783587,5000706⟩,
  ⟨4782620,4999776⟩
]

theorem screenA109300Block00384_00416 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00384 screenA109300Boundary00416 screenA109300Rows00384_00416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 384 screenA109300Rows00384_00416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows00416_00448 : List CellEndpoint := [
  ⟨4781655,4998848⟩,
  ⟨4780692,4997922⟩,
  ⟨4779731,4996998⟩,
  ⟨4778773,4996076⟩,
  ⟨4777816,4995156⟩,
  ⟨4776862,4994238⟩,
  ⟨4775909,4993322⟩,
  ⟨4774959,4992408⟩,
  ⟨4774011,4991496⟩,
  ⟨4773064,4990586⟩,
  ⟨4772120,4989678⟩,
  ⟨4771178,4988772⟩,
  ⟨4770238,4987868⟩,
  ⟨4769300,4986966⟩,
  ⟨4768364,4986066⟩,
  ⟨4767430,4985168⟩,
  ⟨4766498,4984272⟩,
  ⟨4765568,4983377⟩,
  ⟨4764640,4982485⟩,
  ⟨4763714,4981594⟩,
  ⟨4762789,4980706⟩,
  ⟨4761867,4979819⟩,
  ⟨4760947,4978934⟩,
  ⟨4760029,4978051⟩,
  ⟨4759112,4977170⟩,
  ⟨4758198,4976291⟩,
  ⟨4757285,4975414⟩,
  ⟨4756374,4974538⟩,
  ⟨4755465,4973664⟩,
  ⟨4754558,4972793⟩,
  ⟨4753653,4971923⟩,
  ⟨4752750,4971054⟩
]

theorem screenA109300Block00416_00448 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00416 screenA109300Boundary00448 screenA109300Rows00416_00448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 416 screenA109300Rows00416_00448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows00448_00480 : List CellEndpoint := [
  ⟨4751849,4970188⟩,
  ⟨4750949,4969323⟩,
  ⟨4750052,4968460⟩,
  ⟨4749156,4967599⟩,
  ⟨4748262,4966740⟩,
  ⟨4747369,4965882⟩,
  ⟨4746479,4965026⟩,
  ⟨4745590,4964172⟩,
  ⟨4744704,4963320⟩,
  ⟨4743819,4962469⟩,
  ⟨4742935,4961621⟩,
  ⟨4742054,4960773⟩,
  ⟨4741174,4959928⟩,
  ⟨4740296,4959084⟩,
  ⟨4739420,4958242⟩,
  ⟨4738546,4957402⟩,
  ⟨4737673,4956563⟩,
  ⟨4736802,4955726⟩,
  ⟨4735933,4954891⟩,
  ⟨4735065,4954057⟩,
  ⟨4734199,4953225⟩,
  ⟨4733335,4952394⟩,
  ⟨4732472,4951566⟩,
  ⟨4731612,4950739⟩,
  ⟨4730752,4949913⟩,
  ⟨4729895,4949089⟩,
  ⟨4729039,4948267⟩,
  ⟨4728185,4947446⟩,
  ⟨4727333,4946627⟩,
  ⟨4726482,4945810⟩,
  ⟨4725633,4944994⟩,
  ⟨4724785,4944180⟩
]

theorem screenA109300Block00448_00480 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00448 screenA109300Boundary00480 screenA109300Rows00448_00480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 448 screenA109300Rows00448_00480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows00480_00512 : List CellEndpoint := [
  ⟨4723939,4943367⟩,
  ⟨4723095,4942556⟩,
  ⟨4722252,4941746⟩,
  ⟨4721411,4940938⟩,
  ⟨4720571,4940132⟩,
  ⟨4719733,4939327⟩,
  ⟨4718897,4938523⟩,
  ⟨4718062,4937721⟩,
  ⟨4717229,4936921⟩,
  ⟨4716398,4936122⟩,
  ⟨4715567,4935325⟩,
  ⟨4714739,4934529⟩,
  ⟨4713912,4933735⟩,
  ⟨4713087,4932942⟩,
  ⟨4712263,4932150⟩,
  ⟨4711440,4931361⟩,
  ⟨4710619,4930572⟩,
  ⟨4709800,4929785⟩,
  ⟨4708982,4929000⟩,
  ⟨4708166,4928216⟩,
  ⟨4707351,4927433⟩,
  ⟨4706538,4926652⟩,
  ⟨4705726,4925873⟩,
  ⟨4704916,4925094⟩,
  ⟨4704107,4924318⟩,
  ⟨4703300,4923542⟩,
  ⟨4702494,4922768⟩,
  ⟨4701689,4921996⟩,
  ⟨4700886,4921225⟩,
  ⟨4700085,4920455⟩,
  ⟨4699285,4919687⟩,
  ⟨4698486,4918920⟩
]

theorem screenA109300Block00480_00512 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00480 screenA109300Boundary00512 screenA109300Rows00480_00512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 480 screenA109300Rows00480_00512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows00000_00064 : List CellEndpoint := screenA109300Rows00000_00032++screenA109300Rows00032_00064
theorem screenA109300Block00000_00064 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00000 screenA109300Boundary00064 screenA109300Rows00000_00064 :=
  screenA109300Block00000_00032.append screenA109300Block00032_00064

def screenA109300Rows00064_00128 : List CellEndpoint := screenA109300Rows00064_00096++screenA109300Rows00096_00128
theorem screenA109300Block00064_00128 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00064 screenA109300Boundary00128 screenA109300Rows00064_00128 :=
  screenA109300Block00064_00096.append screenA109300Block00096_00128

def screenA109300Rows00000_00128 : List CellEndpoint := screenA109300Rows00000_00064++screenA109300Rows00064_00128
theorem screenA109300Block00000_00128 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00000 screenA109300Boundary00128 screenA109300Rows00000_00128 :=
  screenA109300Block00000_00064.append screenA109300Block00064_00128

def screenA109300Rows00128_00192 : List CellEndpoint := screenA109300Rows00128_00160++screenA109300Rows00160_00192
theorem screenA109300Block00128_00192 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00128 screenA109300Boundary00192 screenA109300Rows00128_00192 :=
  screenA109300Block00128_00160.append screenA109300Block00160_00192

def screenA109300Rows00192_00256 : List CellEndpoint := screenA109300Rows00192_00224++screenA109300Rows00224_00256
theorem screenA109300Block00192_00256 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00192 screenA109300Boundary00256 screenA109300Rows00192_00256 :=
  screenA109300Block00192_00224.append screenA109300Block00224_00256

def screenA109300Rows00128_00256 : List CellEndpoint := screenA109300Rows00128_00192++screenA109300Rows00192_00256
theorem screenA109300Block00128_00256 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00128 screenA109300Boundary00256 screenA109300Rows00128_00256 :=
  screenA109300Block00128_00192.append screenA109300Block00192_00256

def screenA109300Rows00000_00256 : List CellEndpoint := screenA109300Rows00000_00128++screenA109300Rows00128_00256
theorem screenA109300Block00000_00256 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00000 screenA109300Boundary00256 screenA109300Rows00000_00256 :=
  screenA109300Block00000_00128.append screenA109300Block00128_00256

def screenA109300Rows00256_00320 : List CellEndpoint := screenA109300Rows00256_00288++screenA109300Rows00288_00320
theorem screenA109300Block00256_00320 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00256 screenA109300Boundary00320 screenA109300Rows00256_00320 :=
  screenA109300Block00256_00288.append screenA109300Block00288_00320

def screenA109300Rows00320_00384 : List CellEndpoint := screenA109300Rows00320_00352++screenA109300Rows00352_00384
theorem screenA109300Block00320_00384 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00320 screenA109300Boundary00384 screenA109300Rows00320_00384 :=
  screenA109300Block00320_00352.append screenA109300Block00352_00384

def screenA109300Rows00256_00384 : List CellEndpoint := screenA109300Rows00256_00320++screenA109300Rows00320_00384
theorem screenA109300Block00256_00384 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00256 screenA109300Boundary00384 screenA109300Rows00256_00384 :=
  screenA109300Block00256_00320.append screenA109300Block00320_00384

def screenA109300Rows00384_00448 : List CellEndpoint := screenA109300Rows00384_00416++screenA109300Rows00416_00448
theorem screenA109300Block00384_00448 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00384 screenA109300Boundary00448 screenA109300Rows00384_00448 :=
  screenA109300Block00384_00416.append screenA109300Block00416_00448

def screenA109300Rows00448_00512 : List CellEndpoint := screenA109300Rows00448_00480++screenA109300Rows00480_00512
theorem screenA109300Block00448_00512 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00448 screenA109300Boundary00512 screenA109300Rows00448_00512 :=
  screenA109300Block00448_00480.append screenA109300Block00480_00512

def screenA109300Rows00384_00512 : List CellEndpoint := screenA109300Rows00384_00448++screenA109300Rows00448_00512
theorem screenA109300Block00384_00512 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00384 screenA109300Boundary00512 screenA109300Rows00384_00512 :=
  screenA109300Block00384_00448.append screenA109300Block00448_00512

def screenA109300Rows00256_00512 : List CellEndpoint := screenA109300Rows00256_00384++screenA109300Rows00384_00512
theorem screenA109300Block00256_00512 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00256 screenA109300Boundary00512 screenA109300Rows00256_00512 :=
  screenA109300Block00256_00384.append screenA109300Block00384_00512

def screenA109300Rows00000_00512 : List CellEndpoint := screenA109300Rows00000_00256++screenA109300Rows00256_00512
theorem screenA109300Block00000_00512 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00000 screenA109300Boundary00512 screenA109300Rows00000_00512 :=
  screenA109300Block00000_00256.append screenA109300Block00256_00512

end V8.RealModel.ScreenGrid
