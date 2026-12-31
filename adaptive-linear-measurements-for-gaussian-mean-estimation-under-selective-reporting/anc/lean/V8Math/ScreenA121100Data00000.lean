import V8Math.ScreenA121100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA121100Rows00000_00032 : List CellEndpoint := [
  ⟨6823263,8000000⟩,
  ⟨6621330,6979305⟩,
  ⟨6500420,6781837⟩,
  ⟨6413311,6663721⟩,
  ⟨6344956,6578684⟩,
  ⟨6288580,6511991⟩,
  ⟨6240535,6457010⟩,
  ⟨6198629,6410172⟩,
  ⟨6161440,6369333⟩,
  ⟨6127991,6333101⟩,
  ⟨6097583,6300523⟩,
  ⟨6069695,6270912⟩,
  ⟨6043933,6243763⟩,
  ⟨6019987,6218688⟩,
  ⟨5997612,6195386⟩,
  ⟨5976610,6173618⟩,
  ⟨5956818,6153188⟩,
  ⟨5938099,6133938⟩,
  ⟨5920342,6115735⟩,
  ⟨5903448,6098470⟩,
  ⟨5887336,6082047⟩,
  ⟨5871935,6066387⟩,
  ⟨5857183,6051419⟩,
  ⟨5843025,6037083⟩,
  ⟨5829415,6023328⟩,
  ⟨5816310,6010106⟩,
  ⟨5803673,5997376⟩,
  ⟨5791472,5985103⟩,
  ⟨5779675,5973253⟩,
  ⟨5768257,5961798⟩,
  ⟨5757192,5950711⟩,
  ⟨5746460,5939970⟩
]

theorem screenA121100Block00000_00032 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00000 screenA121100Boundary00032 screenA121100Rows00000_00032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 0 screenA121100Rows00000_00032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows00032_00064 : List CellEndpoint := [
  ⟨5736040,5929551⟩,
  ⟨5725914,5919437⟩,
  ⟨5716065,5909609⟩,
  ⟨5706478,5900051⟩,
  ⟨5697139,5890748⟩,
  ⟨5688035,5881687⟩,
  ⟨5679155,5872855⟩,
  ⟨5670487,5864240⟩,
  ⟨5662020,5855831⟩,
  ⟨5653746,5847619⟩,
  ⟨5645656,5839595⟩,
  ⟨5637741,5831749⟩,
  ⟨5629994,5824073⟩,
  ⟨5622408,5816562⟩,
  ⟨5614975,5809206⟩,
  ⟨5607690,5802000⟩,
  ⟨5600546,5794937⟩,
  ⟨5593538,5788012⟩,
  ⟨5586661,5781220⟩,
  ⟨5579910,5774554⟩,
  ⟨5573280,5768011⟩,
  ⟨5566766,5761586⟩,
  ⟨5560365,5755274⟩,
  ⟨5554073,5749072⟩,
  ⟨5547885,5742975⟩,
  ⟨5541799,5736980⟩,
  ⟨5535810,5731084⟩,
  ⟨5529917,5725282⟩,
  ⟨5524114,5719573⟩,
  ⟨5518401,5713953⟩,
  ⟨5512774,5708420⟩,
  ⟨5507230,5702969⟩
]

theorem screenA121100Block00032_00064 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00032 screenA121100Boundary00064 screenA121100Rows00032_00064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 32 screenA121100Rows00032_00064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows00064_00096 : List CellEndpoint := [
  ⟨5501766,5697600⟩,
  ⟨5496381,5692310⟩,
  ⟨5491073,5687095⟩,
  ⟨5485838,5681955⟩,
  ⟨5480675,5676887⟩,
  ⟨5475582,5671888⟩,
  ⟨5470556,5666957⟩,
  ⟨5465597,5662092⟩,
  ⟨5460702,5657292⟩,
  ⟨5455869,5652553⟩,
  ⟨5451098,5647876⟩,
  ⟨5446385,5643258⟩,
  ⟨5441731,5638697⟩,
  ⟨5437133,5634193⟩,
  ⟨5432590,5629743⟩,
  ⟨5428100,5625347⟩,
  ⟨5423663,5621003⟩,
  ⟨5419277,5616709⟩,
  ⟨5414941,5612466⟩,
  ⟨5410654,5608271⟩,
  ⟨5406414,5604123⟩,
  ⟨5402221,5600021⟩,
  ⟨5398073,5595965⟩,
  ⟨5393969,5591953⟩,
  ⟨5389910,5587984⟩,
  ⟨5385892,5584057⟩,
  ⟨5381916,5580171⟩,
  ⟨5377981,5576326⟩,
  ⟨5374086,5572521⟩,
  ⟨5370230,5568754⟩,
  ⟨5366412,5565025⟩,
  ⟨5362632,5561333⟩
]

theorem screenA121100Block00064_00096 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00064 screenA121100Boundary00096 screenA121100Rows00064_00096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 64 screenA121100Rows00064_00096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows00096_00128 : List CellEndpoint := [
  ⟨5358888,5557678⟩,
  ⟨5355180,5554058⟩,
  ⟨5351508,5550473⟩,
  ⟨5347870,5546923⟩,
  ⟨5344266,5543406⟩,
  ⟨5340695,5539922⟩,
  ⟨5337157,5536470⟩,
  ⟨5333651,5533050⟩,
  ⟨5330177,5529661⟩,
  ⟨5326733,5526302⟩,
  ⟨5323319,5522974⟩,
  ⟨5319935,5519675⟩,
  ⟨5316581,5516404⟩,
  ⟨5313255,5513162⟩,
  ⟨5309957,5509948⟩,
  ⟨5306687,5506761⟩,
  ⟨5303444,5503601⟩,
  ⟨5300228,5500468⟩,
  ⟨5297038,5497360⟩,
  ⟨5293874,5494278⟩,
  ⟨5290735,5491221⟩,
  ⟨5287622,5488189⟩,
  ⟨5284533,5485180⟩,
  ⟨5281468,5482196⟩,
  ⟨5278426,5479235⟩,
  ⟨5275409,5476298⟩,
  ⟨5272414,5473383⟩,
  ⟨5269442,5470490⟩,
  ⟨5266492,5467619⟩,
  ⟨5263565,5464770⟩,
  ⟨5260658,5461943⟩,
  ⟨5257774,5459136⟩
]

theorem screenA121100Block00096_00128 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00096 screenA121100Boundary00128 screenA121100Rows00096_00128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 96 screenA121100Rows00096_00128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows00128_00160 : List CellEndpoint := [
  ⟨5254910,5456350⟩,
  ⟨5252067,5453584⟩,
  ⟨5249244,5450838⟩,
  ⟨5246441,5448113⟩,
  ⟨5243658,5445406⟩,
  ⟨5240895,5442719⟩,
  ⟨5238150,5440051⟩,
  ⟨5235425,5437401⟩,
  ⟨5232718,5434769⟩,
  ⟨5230030,5432156⟩,
  ⟨5227360,5429561⟩,
  ⟨5224707,5426983⟩,
  ⟨5222073,5424422⟩,
  ⟨5219455,5421879⟩,
  ⟨5216855,5419352⟩,
  ⟨5214272,5416842⟩,
  ⟨5211705,5414349⟩,
  ⟨5209155,5411871⟩,
  ⟨5206621,5409410⟩,
  ⟨5204104,5406964⟩,
  ⟨5201602,5404534⟩,
  ⟨5199115,5402120⟩,
  ⟨5196644,5399720⟩,
  ⟨5194189,5397335⟩,
  ⟨5191748,5394966⟩,
  ⟨5189322,5392610⟩,
  ⟨5186911,5390269⟩,
  ⟨5184514,5387943⟩,
  ⟨5182132,5385630⟩,
  ⟨5179763,5383331⟩,
  ⟨5177409,5381046⟩,
  ⟨5175068,5378774⟩
]

theorem screenA121100Block00128_00160 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00128 screenA121100Boundary00160 screenA121100Rows00128_00160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 128 screenA121100Rows00128_00160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows00160_00192 : List CellEndpoint := [
  ⟨5172741,5376516⟩,
  ⟨5170428,5374271⟩,
  ⟨5168127,5372039⟩,
  ⟨5165840,5369820⟩,
  ⟨5163566,5367613⟩,
  ⟨5161304,5365419⟩,
  ⟨5159055,5363238⟩,
  ⟨5156819,5361069⟩,
  ⟨5154595,5358911⟩,
  ⟨5152384,5356766⟩,
  ⟨5150184,5354633⟩,
  ⟨5147996,5352512⟩,
  ⟨5145821,5350402⟩,
  ⟨5143657,5348303⟩,
  ⟨5141504,5346216⟩,
  ⟨5139363,5344140⟩,
  ⟨5137233,5342075⟩,
  ⟨5135114,5340021⟩,
  ⟨5133007,5337978⟩,
  ⟨5130910,5335946⟩,
  ⟨5128824,5333924⟩,
  ⟨5126749,5331913⟩,
  ⟨5124685,5329912⟩,
  ⟨5122631,5327921⟩,
  ⟨5120587,5325941⟩,
  ⟨5118554,5323970⟩,
  ⟨5116530,5322010⟩,
  ⟨5114517,5320059⟩,
  ⟨5112514,5318118⟩,
  ⟨5110520,5316187⟩,
  ⟨5108537,5314265⟩,
  ⟨5106563,5312353⟩
]

theorem screenA121100Block00160_00192 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00160 screenA121100Boundary00192 screenA121100Rows00160_00192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 160 screenA121100Rows00160_00192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows00192_00224 : List CellEndpoint := [
  ⟨5104598,5310450⟩,
  ⟨5102643,5308556⟩,
  ⟨5100697,5306672⟩,
  ⟨5098761,5304796⟩,
  ⟨5096834,5302930⟩,
  ⟨5094916,5301072⟩,
  ⟨5093006,5299223⟩,
  ⟨5091106,5297383⟩,
  ⟨5089215,5295552⟩,
  ⟨5087332,5293729⟩,
  ⟨5085458,5291914⟩,
  ⟨5083592,5290108⟩,
  ⟨5081735,5288310⟩,
  ⟨5079887,5286521⟩,
  ⟨5078046,5284739⟩,
  ⟨5076214,5282966⟩,
  ⟨5074391,5281200⟩,
  ⟨5072575,5279443⟩,
  ⟨5070767,5277693⟩,
  ⟨5068967,5275951⟩,
  ⟨5067175,5274217⟩,
  ⟨5065391,5272491⟩,
  ⟨5063615,5270772⟩,
  ⟨5061846,5269060⟩,
  ⟨5060085,5267356⟩,
  ⟨5058331,5265660⟩,
  ⟨5056585,5263970⟩,
  ⟨5054847,5262288⟩,
  ⟨5053115,5260613⟩,
  ⟨5051391,5258945⟩,
  ⟨5049674,5257284⟩,
  ⟨5047964,5255630⟩
]

theorem screenA121100Block00192_00224 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00192 screenA121100Boundary00224 screenA121100Rows00192_00224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 192 screenA121100Rows00192_00224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows00224_00256 : List CellEndpoint := [
  ⟨5046262,5253983⟩,
  ⟨5044566,5252343⟩,
  ⟨5042877,5250710⟩,
  ⟨5041195,5249083⟩,
  ⟨5039520,5247463⟩,
  ⟨5037852,5245850⟩,
  ⟨5036191,5244243⟩,
  ⟨5034536,5242643⟩,
  ⟨5032888,5241050⟩,
  ⟨5031246,5239462⟩,
  ⟨5029611,5237881⟩,
  ⟨5027982,5236306⟩,
  ⟨5026360,5234738⟩,
  ⟨5024744,5233176⟩,
  ⟨5023134,5231620⟩,
  ⟨5021531,5230070⟩,
  ⟨5019934,5228526⟩,
  ⟨5018343,5226988⟩,
  ⟨5016758,5225456⟩,
  ⟨5015179,5223929⟩,
  ⟨5013606,5222409⟩,
  ⟨5012039,5220895⟩,
  ⟨5010478,5219386⟩,
  ⟨5008923,5217883⟩,
  ⟨5007373,5216386⟩,
  ⟨5005829,5214894⟩,
  ⟨5004292,5213408⟩,
  ⟨5002759,5211927⟩,
  ⟨5001233,5210452⟩,
  ⟨4999712,5208982⟩,
  ⟨4998196,5207518⟩,
  ⟨4996686,5206059⟩
]

theorem screenA121100Block00224_00256 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00224 screenA121100Boundary00256 screenA121100Rows00224_00256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 224 screenA121100Rows00224_00256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows00256_00288 : List CellEndpoint := [
  ⟨4995182,5204606⟩,
  ⟨4993682,5203158⟩,
  ⟨4992189,5201715⟩,
  ⟨4990700,5200277⟩,
  ⟨4989217,5198844⟩,
  ⟨4987740,5197417⟩,
  ⟨4986267,5195994⟩,
  ⟨4984800,5194577⟩,
  ⟨4983337,5193165⟩,
  ⟨4981880,5191757⟩,
  ⟨4980428,5190355⟩,
  ⟨4978981,5188957⟩,
  ⟨4977539,5187565⟩,
  ⟨4976102,5186177⟩,
  ⟨4974670,5184794⟩,
  ⟨4973243,5183416⟩,
  ⟨4971820,5182042⟩,
  ⟨4970403,5180674⟩,
  ⟨4968990,5179309⟩,
  ⟨4967582,5177950⟩,
  ⟨4966178,5176595⟩,
  ⟨4964780,5175245⟩,
  ⟨4963386,5173899⟩,
  ⟨4961997,5172558⟩,
  ⟨4960612,5171221⟩,
  ⟨4959232,5169889⟩,
  ⟨4957856,5168561⟩,
  ⟨4956485,5167237⟩,
  ⟨4955118,5165918⟩,
  ⟨4953756,5164603⟩,
  ⟨4952398,5163293⟩,
  ⟨4951045,5161986⟩
]

theorem screenA121100Block00256_00288 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00256 screenA121100Boundary00288 screenA121100Rows00256_00288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 256 screenA121100Rows00256_00288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows00288_00320 : List CellEndpoint := [
  ⟨4949696,5160684⟩,
  ⟨4948351,5159386⟩,
  ⟨4947010,5158093⟩,
  ⟨4945674,5156803⟩,
  ⟨4944342,5155518⟩,
  ⟨4943014,5154237⟩,
  ⟨4941691,5152959⟩,
  ⟨4940371,5151686⟩,
  ⟨4939056,5150417⟩,
  ⟨4937745,5149152⟩,
  ⟨4936437,5147891⟩,
  ⟨4935134,5146633⟩,
  ⟨4933835,5145380⟩,
  ⟨4932540,5144130⟩,
  ⟨4931249,5142885⟩,
  ⟨4929962,5141643⟩,
  ⟨4928678,5140405⟩,
  ⟨4927399,5139171⟩,
  ⟨4926123,5137940⟩,
  ⟨4924852,5136714⟩,
  ⟨4923584,5135491⟩,
  ⟨4922320,5134271⟩,
  ⟨4921059,5133056⟩,
  ⟨4919803,5131844⟩,
  ⟨4918550,5130636⟩,
  ⟨4917301,5129431⟩,
  ⟨4916055,5128230⟩,
  ⟨4914813,5127032⟩,
  ⟨4913575,5125838⟩,
  ⟨4912341,5124647⟩,
  ⟨4911110,5123460⟩,
  ⟨4909882,5122277⟩
]

theorem screenA121100Block00288_00320 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00288 screenA121100Boundary00320 screenA121100Rows00288_00320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 288 screenA121100Rows00288_00320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows00320_00352 : List CellEndpoint := [
  ⟨4908658,5121097⟩,
  ⟨4907438,5119920⟩,
  ⟨4906221,5118747⟩,
  ⟨4905008,5117577⟩,
  ⟨4903798,5116410⟩,
  ⟨4902592,5115247⟩,
  ⟨4901389,5114087⟩,
  ⟨4900189,5112931⟩,
  ⟨4898993,5111777⟩,
  ⟨4897800,5110627⟩,
  ⟨4896610,5109481⟩,
  ⟨4895424,5108337⟩,
  ⟨4894241,5107197⟩,
  ⟨4893061,5106060⟩,
  ⟨4891885,5104926⟩,
  ⟨4890712,5103795⟩,
  ⟨4889542,5102667⟩,
  ⟨4888375,5101543⟩,
  ⟨4887212,5100421⟩,
  ⟨4886051,5099303⟩,
  ⟨4884894,5098188⟩,
  ⟨4883740,5097075⟩,
  ⟨4882589,5095966⟩,
  ⟨4881441,5094860⟩,
  ⟨4880296,5093757⟩,
  ⟨4879155,5092657⟩,
  ⟨4878016,5091559⟩,
  ⟨4876880,5090465⟩,
  ⟨4875748,5089374⟩,
  ⟨4874618,5088285⟩,
  ⟨4873492,5087200⟩,
  ⟨4872368,5086117⟩
]

theorem screenA121100Block00320_00352 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00320 screenA121100Boundary00352 screenA121100Rows00320_00352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 320 screenA121100Rows00320_00352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows00352_00384 : List CellEndpoint := [
  ⟨4871247,5085037⟩,
  ⟨4870129,5083960⟩,
  ⟨4869015,5082886⟩,
  ⟨4867903,5081815⟩,
  ⟨4866793,5080746⟩,
  ⟨4865687,5079680⟩,
  ⟨4864584,5078617⟩,
  ⟨4863483,5077557⟩,
  ⟨4862386,5076500⟩,
  ⟨4861291,5075445⟩,
  ⟨4860199,5074393⟩,
  ⟨4859109,5073344⟩,
  ⟨4858023,5072297⟩,
  ⟨4856939,5071253⟩,
  ⟨4855858,5070212⟩,
  ⟨4854779,5069173⟩,
  ⟨4853704,5068137⟩,
  ⟨4852631,5067104⟩,
  ⟨4851561,5066073⟩,
  ⟨4850493,5065045⟩,
  ⟨4849428,5064019⟩,
  ⟨4848366,5062996⟩,
  ⟨4847306,5061975⟩,
  ⟨4846249,5060957⟩,
  ⟨4845194,5059942⟩,
  ⟨4844142,5058929⟩,
  ⟨4843093,5057919⟩,
  ⟨4842046,5056911⟩,
  ⟨4841002,5055905⟩,
  ⟨4839960,5054902⟩,
  ⟨4838921,5053901⟩,
  ⟨4837884,5052903⟩
]

theorem screenA121100Block00352_00384 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00352 screenA121100Boundary00384 screenA121100Rows00352_00384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 352 screenA121100Rows00352_00384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows00384_00416 : List CellEndpoint := [
  ⟨4836850,5051907⟩,
  ⟨4835818,5050914⟩,
  ⟨4834789,5049923⟩,
  ⟨4833762,5048934⟩,
  ⟨4832737,5047948⟩,
  ⟨4831715,5046964⟩,
  ⟨4830696,5045983⟩,
  ⟨4829679,5045004⟩,
  ⟨4828664,5044027⟩,
  ⟨4827652,5043052⟩,
  ⟨4826642,5042080⟩,
  ⟨4825634,5041110⟩,
  ⟨4824629,5040142⟩,
  ⟨4823626,5039177⟩,
  ⟨4822625,5038214⟩,
  ⟨4821627,5037253⟩,
  ⟨4820631,5036294⟩,
  ⟨4819637,5035338⟩,
  ⟨4818645,5034383⟩,
  ⟨4817656,5033431⟩,
  ⟨4816669,5032482⟩,
  ⟨4815685,5031534⟩,
  ⟨4814702,5030588⟩,
  ⟨4813722,5029645⟩,
  ⟨4812744,5028704⟩,
  ⟨4811768,5027765⟩,
  ⟨4810795,5026828⟩,
  ⟨4809823,5025893⟩,
  ⟨4808854,5024960⟩,
  ⟨4807887,5024030⟩,
  ⟨4806922,5023101⟩,
  ⟨4805959,5022175⟩
]

theorem screenA121100Block00384_00416 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00384 screenA121100Boundary00416 screenA121100Rows00384_00416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 384 screenA121100Rows00384_00416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows00416_00448 : List CellEndpoint := [
  ⟨4804998,5021251⟩,
  ⟨4804040,5020328⟩,
  ⟨4803083,5019408⟩,
  ⟨4802129,5018490⟩,
  ⟨4801177,5017574⟩,
  ⟨4800227,5016660⟩,
  ⟨4799279,5015748⟩,
  ⟨4798333,5014838⟩,
  ⟨4797389,5013929⟩,
  ⟨4796447,5013023⟩,
  ⟨4795507,5012119⟩,
  ⟨4794569,5011217⟩,
  ⟨4793633,5010317⟩,
  ⟨4792699,5009418⟩,
  ⟨4791768,5008522⟩,
  ⟨4790838,5007628⟩,
  ⟨4789910,5006735⟩,
  ⟨4788984,5005845⟩,
  ⟨4788060,5004956⟩,
  ⟨4787138,5004069⟩,
  ⟨4786218,5003184⟩,
  ⟨4785300,5002302⟩,
  ⟨4784384,5001420⟩,
  ⟨4783470,5000541⟩,
  ⟨4782558,4999664⟩,
  ⟨4781647,4998788⟩,
  ⟨4780739,4997915⟩,
  ⟨4779832,4997043⟩,
  ⟨4778928,4996173⟩,
  ⟨4778025,4995304⟩,
  ⟨4777124,4994438⟩,
  ⟨4776225,4993573⟩
]

theorem screenA121100Block00416_00448 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00416 screenA121100Boundary00448 screenA121100Rows00416_00448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 416 screenA121100Rows00416_00448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows00448_00480 : List CellEndpoint := [
  ⟨4775327,4992711⟩,
  ⟨4774432,4991850⟩,
  ⟨4773538,4990990⟩,
  ⟨4772647,4990133⟩,
  ⟨4771757,4989277⟩,
  ⟨4770869,4988423⟩,
  ⟨4769982,4987571⟩,
  ⟨4769098,4986720⟩,
  ⟨4768215,4985872⟩,
  ⟨4767334,4985025⟩,
  ⟨4766455,4984179⟩,
  ⟨4765577,4983336⟩,
  ⟨4764702,4982494⟩,
  ⟨4763828,4981654⟩,
  ⟨4762955,4980815⟩,
  ⟨4762085,4979978⟩,
  ⟨4761216,4979143⟩,
  ⟨4760349,4978310⟩,
  ⟨4759484,4977478⟩,
  ⟨4758620,4976648⟩,
  ⟨4757758,4975819⟩,
  ⟨4756898,4974992⟩,
  ⟨4756040,4974167⟩,
  ⟨4755183,4973343⟩,
  ⟨4754328,4972521⟩,
  ⟨4753474,4971701⟩,
  ⟨4752622,4970882⟩,
  ⟨4751772,4970065⟩,
  ⟨4750923,4969250⟩,
  ⟨4750077,4968436⟩,
  ⟨4749231,4967623⟩,
  ⟨4748388,4966812⟩
]

theorem screenA121100Block00448_00480 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00448 screenA121100Boundary00480 screenA121100Rows00448_00480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 448 screenA121100Rows00448_00480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows00480_00512 : List CellEndpoint := [
  ⟨4747546,4966003⟩,
  ⟨4746705,4965195⟩,
  ⟨4745866,4964389⟩,
  ⟨4745029,4963585⟩,
  ⟨4744193,4962781⟩,
  ⟨4743359,4961980⟩,
  ⟨4742527,4961180⟩,
  ⟨4741696,4960381⟩,
  ⟨4740867,4959585⟩,
  ⟨4740039,4958789⟩,
  ⟨4739213,4957995⟩,
  ⟨4738388,4957203⟩,
  ⟨4737565,4956412⟩,
  ⟨4736743,4955622⟩,
  ⟨4735923,4954834⟩,
  ⟨4735104,4954048⟩,
  ⟨4734287,4953263⟩,
  ⟨4733472,4952479⟩,
  ⟨4732658,4951697⟩,
  ⟨4731845,4950917⟩,
  ⟨4731034,4950137⟩,
  ⟨4730225,4949360⟩,
  ⟨4729417,4948583⟩,
  ⟨4728610,4947808⟩,
  ⟨4727805,4947035⟩,
  ⟨4727002,4946263⟩,
  ⟨4726199,4945492⟩,
  ⟨4725399,4944723⟩,
  ⟨4724599,4943955⟩,
  ⟨4723802,4943189⟩,
  ⟨4723005,4942424⟩,
  ⟨4722210,4941660⟩
]

theorem screenA121100Block00480_00512 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00480 screenA121100Boundary00512 screenA121100Rows00480_00512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 480 screenA121100Rows00480_00512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows00000_00064 : List CellEndpoint := screenA121100Rows00000_00032++screenA121100Rows00032_00064
theorem screenA121100Block00000_00064 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00000 screenA121100Boundary00064 screenA121100Rows00000_00064 :=
  screenA121100Block00000_00032.append screenA121100Block00032_00064

def screenA121100Rows00064_00128 : List CellEndpoint := screenA121100Rows00064_00096++screenA121100Rows00096_00128
theorem screenA121100Block00064_00128 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00064 screenA121100Boundary00128 screenA121100Rows00064_00128 :=
  screenA121100Block00064_00096.append screenA121100Block00096_00128

def screenA121100Rows00000_00128 : List CellEndpoint := screenA121100Rows00000_00064++screenA121100Rows00064_00128
theorem screenA121100Block00000_00128 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00000 screenA121100Boundary00128 screenA121100Rows00000_00128 :=
  screenA121100Block00000_00064.append screenA121100Block00064_00128

def screenA121100Rows00128_00192 : List CellEndpoint := screenA121100Rows00128_00160++screenA121100Rows00160_00192
theorem screenA121100Block00128_00192 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00128 screenA121100Boundary00192 screenA121100Rows00128_00192 :=
  screenA121100Block00128_00160.append screenA121100Block00160_00192

def screenA121100Rows00192_00256 : List CellEndpoint := screenA121100Rows00192_00224++screenA121100Rows00224_00256
theorem screenA121100Block00192_00256 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00192 screenA121100Boundary00256 screenA121100Rows00192_00256 :=
  screenA121100Block00192_00224.append screenA121100Block00224_00256

def screenA121100Rows00128_00256 : List CellEndpoint := screenA121100Rows00128_00192++screenA121100Rows00192_00256
theorem screenA121100Block00128_00256 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00128 screenA121100Boundary00256 screenA121100Rows00128_00256 :=
  screenA121100Block00128_00192.append screenA121100Block00192_00256

def screenA121100Rows00000_00256 : List CellEndpoint := screenA121100Rows00000_00128++screenA121100Rows00128_00256
theorem screenA121100Block00000_00256 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00000 screenA121100Boundary00256 screenA121100Rows00000_00256 :=
  screenA121100Block00000_00128.append screenA121100Block00128_00256

def screenA121100Rows00256_00320 : List CellEndpoint := screenA121100Rows00256_00288++screenA121100Rows00288_00320
theorem screenA121100Block00256_00320 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00256 screenA121100Boundary00320 screenA121100Rows00256_00320 :=
  screenA121100Block00256_00288.append screenA121100Block00288_00320

def screenA121100Rows00320_00384 : List CellEndpoint := screenA121100Rows00320_00352++screenA121100Rows00352_00384
theorem screenA121100Block00320_00384 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00320 screenA121100Boundary00384 screenA121100Rows00320_00384 :=
  screenA121100Block00320_00352.append screenA121100Block00352_00384

def screenA121100Rows00256_00384 : List CellEndpoint := screenA121100Rows00256_00320++screenA121100Rows00320_00384
theorem screenA121100Block00256_00384 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00256 screenA121100Boundary00384 screenA121100Rows00256_00384 :=
  screenA121100Block00256_00320.append screenA121100Block00320_00384

def screenA121100Rows00384_00448 : List CellEndpoint := screenA121100Rows00384_00416++screenA121100Rows00416_00448
theorem screenA121100Block00384_00448 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00384 screenA121100Boundary00448 screenA121100Rows00384_00448 :=
  screenA121100Block00384_00416.append screenA121100Block00416_00448

def screenA121100Rows00448_00512 : List CellEndpoint := screenA121100Rows00448_00480++screenA121100Rows00480_00512
theorem screenA121100Block00448_00512 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00448 screenA121100Boundary00512 screenA121100Rows00448_00512 :=
  screenA121100Block00448_00480.append screenA121100Block00480_00512

def screenA121100Rows00384_00512 : List CellEndpoint := screenA121100Rows00384_00448++screenA121100Rows00448_00512
theorem screenA121100Block00384_00512 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00384 screenA121100Boundary00512 screenA121100Rows00384_00512 :=
  screenA121100Block00384_00448.append screenA121100Block00448_00512

def screenA121100Rows00256_00512 : List CellEndpoint := screenA121100Rows00256_00384++screenA121100Rows00384_00512
theorem screenA121100Block00256_00512 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00256 screenA121100Boundary00512 screenA121100Rows00256_00512 :=
  screenA121100Block00256_00384.append screenA121100Block00384_00512

def screenA121100Rows00000_00512 : List CellEndpoint := screenA121100Rows00000_00256++screenA121100Rows00256_00512
theorem screenA121100Block00000_00512 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00000 screenA121100Boundary00512 screenA121100Rows00000_00512 :=
  screenA121100Block00000_00256.append screenA121100Block00256_00512

end V8.RealModel.ScreenGrid
