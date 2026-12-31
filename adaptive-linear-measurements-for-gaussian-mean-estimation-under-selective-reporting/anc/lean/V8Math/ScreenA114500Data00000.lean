import V8Math.ScreenA114500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA114500Rows00000_00032 : List CellEndpoint := [
  ⟨6813462,8000000⟩,
  ⟨6611241,6969715⟩,
  ⟨6490152,6771978⟩,
  ⟨6402909,6653695⟩,
  ⟨6334447,6568533⟩,
  ⟨6277980,6501741⟩,
  ⟨6229857,6446676⟩,
  ⟨6187883,6399765⟩,
  ⟨6150632,6358862⟩,
  ⟨6117127,6322573⟩,
  ⟨6086667,6289943⟩,
  ⟨6058731,6260284⟩,
  ⟨6032924,6233091⟩,
  ⟨6008937,6207975⟩,
  ⟨5986523,6184635⟩,
  ⟨5965484,6162830⟩,
  ⟨5945656,6142366⟩,
  ⟨5926904,6123083⟩,
  ⟨5909115,6104850⟩,
  ⟨5892190,6087555⟩,
  ⟨5876049,6071105⟩,
  ⟨5860620,6055417⟩,
  ⟨5845840,6040423⟩,
  ⟨5831657,6026063⟩,
  ⟨5818021,6012283⟩,
  ⟨5804892,5999038⟩,
  ⟨5792232,5986286⟩,
  ⟨5780007,5973991⟩,
  ⟨5768188,5962120⟩,
  ⟨5756748,5950645⟩,
  ⟨5745663,5939539⟩,
  ⟨5734910,5928778⟩
]

theorem screenA114500Block00000_00032 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00000 screenA114500Boundary00032 screenA114500Rows00000_00032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 0 screenA114500Rows00000_00032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows00032_00064 : List CellEndpoint := [
  ⟨5724470,5918341⟩,
  ⟨5714325,5908208⟩,
  ⟨5704457,5898362⟩,
  ⟨5694851,5888787⟩,
  ⟨5685494,5879467⟩,
  ⟨5676373,5870390⟩,
  ⟨5667475,5861541⟩,
  ⟨5658790,5852910⟩,
  ⟨5650307,5844486⟩,
  ⟨5642017,5836259⟩,
  ⟨5633911,5828220⟩,
  ⟨5625981,5820359⟩,
  ⟨5618218,5812670⟩,
  ⟨5610617,5805144⟩,
  ⟨5603169,5797775⟩,
  ⟨5595869,5790555⟩,
  ⟨5588711,5783479⟩,
  ⟨5581689,5776541⟩,
  ⟨5574799,5769736⟩,
  ⟨5568034,5763058⟩,
  ⟨5561390,5756502⟩,
  ⟨5554864,5750065⟩,
  ⟨5548450,5743741⟩,
  ⟨5542144,5737527⟩,
  ⟨5535944,5731418⟩,
  ⟨5529846,5725412⟩,
  ⟨5523845,5719504⟩,
  ⟨5517939,5713692⟩,
  ⟨5512125,5707972⟩,
  ⟨5506400,5702341⟩,
  ⟨5500761,5696797⟩,
  ⟨5495205,5691336⟩
]

theorem screenA114500Block00032_00064 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00032 screenA114500Boundary00064 screenA114500Rows00032_00064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 32 screenA114500Rows00032_00064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows00064_00096 : List CellEndpoint := [
  ⟨5489731,5685957⟩,
  ⟨5484335,5680656⟩,
  ⟨5479015,5675432⟩,
  ⟨5473769,5670281⟩,
  ⟨5468596,5665203⟩,
  ⟨5463492,5660194⟩,
  ⟨5458456,5655254⟩,
  ⟨5453486,5650380⟩,
  ⟨5448581,5645569⟩,
  ⟨5443738,5640822⟩,
  ⟨5438957,5636135⟩,
  ⟨5434234,5631508⟩,
  ⟨5429570,5626938⟩,
  ⟨5424962,5622425⟩,
  ⟨5420410,5617966⟩,
  ⟨5415911,5613562⟩,
  ⟨5411464,5609209⟩,
  ⟨5407069,5604907⟩,
  ⟨5402724,5600655⟩,
  ⟨5398427,5596452⟩,
  ⟨5394178,5592295⟩,
  ⟨5389976,5588186⟩,
  ⟨5385819,5584121⟩,
  ⟨5381707,5580101⟩,
  ⟨5377639,5576124⟩,
  ⟨5373613,5572189⟩,
  ⟨5369628,5568296⟩,
  ⟨5365685,5564443⟩,
  ⟨5361781,5560630⟩,
  ⟨5357917,5556855⟩,
  ⟨5354091,5553119⟩,
  ⟨5350302,5549420⟩
]

theorem screenA114500Block00064_00096 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00064 screenA114500Boundary00096 screenA114500Rows00064_00096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 64 screenA114500Rows00064_00096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows00096_00128 : List CellEndpoint := [
  ⟨5346550,5545757⟩,
  ⟨5342835,5542130⟩,
  ⟨5339154,5538538⟩,
  ⟨5335508,5534980⟩,
  ⟨5331896,5531456⟩,
  ⟨5328318,5527965⟩,
  ⟨5324772,5524506⟩,
  ⟨5321258,5521079⟩,
  ⟨5317776,5517683⟩,
  ⟨5314325,5514317⟩,
  ⟨5310904,5510982⟩,
  ⟨5307512,5507676⟩,
  ⟨5304150,5504399⟩,
  ⟨5300817,5501150⟩,
  ⟨5297512,5497930⟩,
  ⟨5294235,5494736⟩,
  ⟨5290985,5491570⟩,
  ⟨5287761,5488430⟩,
  ⟨5284564,5485316⟩,
  ⟨5281393,5482227⟩,
  ⟨5278248,5479164⟩,
  ⟨5275127,5476125⟩,
  ⟨5272031,5473111⟩,
  ⟨5268959,5470120⟩,
  ⟨5265912,5467153⟩,
  ⟨5262887,5464209⟩,
  ⟨5259886,5461288⟩,
  ⟨5256907,5458390⟩,
  ⟨5253951,5455513⟩,
  ⟨5251016,5452658⟩,
  ⟨5248104,5449824⟩,
  ⟨5245213,5447012⟩
]

theorem screenA114500Block00096_00128 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00096 screenA114500Boundary00128 screenA114500Rows00096_00128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 96 screenA114500Rows00096_00128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows00128_00160 : List CellEndpoint := [
  ⟨5242342,5444220⟩,
  ⟨5239493,5441448⟩,
  ⟨5236664,5438697⟩,
  ⟨5233855,5435965⟩,
  ⟨5231065,5433253⟩,
  ⟨5228296,5430560⟩,
  ⟨5225545,5427886⟩,
  ⟨5222814,5425231⟩,
  ⟨5220101,5422594⟩,
  ⟨5217406,5419975⟩,
  ⟨5214730,5417374⟩,
  ⟨5212072,5414791⟩,
  ⟨5209431,5412225⟩,
  ⟨5206808,5409676⟩,
  ⟨5204202,5407144⟩,
  ⟨5201612,5404629⟩,
  ⟨5199040,5402130⟩,
  ⟨5196484,5399647⟩,
  ⟨5193944,5397181⟩,
  ⟨5191421,5394730⟩,
  ⟨5188913,5392295⟩,
  ⟨5186421,5389875⟩,
  ⟨5183944,5387470⟩,
  ⟨5181483,5385080⟩,
  ⟨5179037,5382705⟩,
  ⟨5176605,5380345⟩,
  ⟨5174189,5377999⟩,
  ⟨5171786,5375667⟩,
  ⟨5169398,5373350⟩,
  ⟨5167024,5371046⟩,
  ⟨5164665,5368756⟩,
  ⟨5162319,5366479⟩
]

theorem screenA114500Block00128_00160 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00128 screenA114500Boundary00160 screenA114500Rows00128_00160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 128 screenA114500Rows00128_00160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows00160_00192 : List CellEndpoint := [
  ⟨5159986,5364216⟩,
  ⟨5157667,5361966⟩,
  ⟨5155361,5359729⟩,
  ⟨5153069,5357505⟩,
  ⟨5150789,5355294⟩,
  ⟨5148523,5353095⟩,
  ⟨5146269,5350909⟩,
  ⟨5144027,5348735⟩,
  ⟨5141798,5346574⟩,
  ⟨5139581,5344424⟩,
  ⟨5137377,5342286⟩,
  ⟨5135184,5340160⟩,
  ⟨5133003,5338045⟩,
  ⟨5130834,5335942⟩,
  ⟨5128676,5333850⟩,
  ⟨5126530,5331770⟩,
  ⟨5124395,5329701⟩,
  ⟨5122272,5327642⟩,
  ⟨5120159,5325595⟩,
  ⟨5118058,5323558⟩,
  ⟨5115967,5321532⟩,
  ⟨5113887,5319516⟩,
  ⟨5111818,5317511⟩,
  ⟨5109759,5315516⟩,
  ⟨5107710,5313531⟩,
  ⟨5105672,5311556⟩,
  ⟨5103644,5309591⟩,
  ⟨5101626,5307636⟩,
  ⟨5099618,5305691⟩,
  ⟨5097620,5303756⟩,
  ⟨5095631,5301830⟩,
  ⟨5093653,5299913⟩
]

theorem screenA114500Block00160_00192 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00160 screenA114500Boundary00192 screenA114500Rows00160_00192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 160 screenA114500Rows00160_00192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows00192_00224 : List CellEndpoint := [
  ⟨5091684,5298006⟩,
  ⟨5089724,5296108⟩,
  ⟨5087774,5294219⟩,
  ⟨5085833,5292340⟩,
  ⟨5083901,5290469⟩,
  ⟨5081978,5288607⟩,
  ⟨5080064,5286754⟩,
  ⟨5078159,5284910⟩,
  ⟨5076263,5283075⟩,
  ⟨5074376,5281248⟩,
  ⟨5072498,5279429⟩,
  ⟨5070628,5277619⟩,
  ⟨5068766,5275817⟩,
  ⟨5066913,5274024⟩,
  ⟨5065069,5272238⟩,
  ⟨5063232,5270461⟩,
  ⟨5061404,5268692⟩,
  ⟨5059584,5266930⟩,
  ⟨5057772,5265177⟩,
  ⟨5055968,5263431⟩,
  ⟨5054171,5261693⟩,
  ⟨5052383,5259963⟩,
  ⟨5050602,5258240⟩,
  ⟨5048829,5256525⟩,
  ⟨5047064,5254817⟩,
  ⟨5045306,5253116⟩,
  ⟨5043556,5251423⟩,
  ⟨5041813,5249737⟩,
  ⟨5040077,5248058⟩,
  ⟨5038349,5246387⟩,
  ⟨5036628,5244722⟩,
  ⟨5034914,5243064⟩
]

theorem screenA114500Block00192_00224 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00192 screenA114500Boundary00224 screenA114500Rows00192_00224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 192 screenA114500Rows00192_00224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows00224_00256 : List CellEndpoint := [
  ⟨5033207,5241414⟩,
  ⟨5031508,5239770⟩,
  ⟨5029815,5238133⟩,
  ⟨5028129,5236503⟩,
  ⟨5026450,5234879⟩,
  ⟨5024778,5233262⟩,
  ⟨5023112,5231652⟩,
  ⟨5021453,5230048⟩,
  ⟨5019801,5228451⟩,
  ⟨5018155,5226860⟩,
  ⟨5016516,5225275⟩,
  ⟨5014884,5223697⟩,
  ⟨5013257,5222125⟩,
  ⟨5011637,5220559⟩,
  ⟨5010024,5218999⟩,
  ⟨5008417,5217446⟩,
  ⟨5006815,5215898⟩,
  ⟨5005220,5214357⟩,
  ⟨5003632,5212821⟩,
  ⟨5002049,5211292⟩,
  ⟨5000472,5209768⟩,
  ⟨4998901,5208250⟩,
  ⟨4997336,5206738⟩,
  ⟨4995777,5205232⟩,
  ⟨4994224,5203731⟩,
  ⟨4992677,5202236⟩,
  ⟨4991135,5200746⟩,
  ⟨4989599,5199262⟩,
  ⟨4988068,5197784⟩,
  ⟨4986544,5196311⟩,
  ⟨4985024,5194843⟩,
  ⟨4983511,5193381⟩
]

theorem screenA114500Block00224_00256 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00224 screenA114500Boundary00256 screenA114500Rows00224_00256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 224 screenA114500Rows00224_00256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows00256_00288 : List CellEndpoint := [
  ⟨4982002,5191924⟩,
  ⟨4980500,5190473⟩,
  ⟨4979002,5189026⟩,
  ⟨4977510,5187585⟩,
  ⟨4976023,5186149⟩,
  ⟨4974542,5184718⟩,
  ⟨4973066,5183293⟩,
  ⟨4971595,5181872⟩,
  ⟨4970129,5180457⟩,
  ⟨4968668,5179046⟩,
  ⟨4967212,5177640⟩,
  ⟨4965762,5176240⟩,
  ⟨4964316,5174844⟩,
  ⟨4962876,5173453⟩,
  ⟨4961440,5172067⟩,
  ⟨4960009,5170685⟩,
  ⟨4958583,5169309⟩,
  ⟨4957162,5167937⟩,
  ⟨4955746,5166570⟩,
  ⟨4954334,5165207⟩,
  ⟨4952927,5163849⟩,
  ⟨4951525,5162496⟩,
  ⟨4950128,5161147⟩,
  ⟨4948735,5159802⟩,
  ⟨4947347,5158463⟩,
  ⟨4945963,5157127⟩,
  ⟨4944584,5155796⟩,
  ⟨4943210,5154470⟩,
  ⟨4941840,5153147⟩,
  ⟨4940474,5151829⟩,
  ⟨4939113,5150516⟩,
  ⟨4937756,5149206⟩
]

theorem screenA114500Block00256_00288 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00256 screenA114500Boundary00288 screenA114500Rows00256_00288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 256 screenA114500Rows00256_00288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows00288_00320 : List CellEndpoint := [
  ⟨4936403,5147901⟩,
  ⟨4935055,5146601⟩,
  ⟨4933711,5145304⟩,
  ⟨4932372,5144011⟩,
  ⟨4931036,5142723⟩,
  ⟨4929705,5141439⟩,
  ⟨4928378,5140158⟩,
  ⟨4927055,5138882⟩,
  ⟨4925737,5137610⟩,
  ⟨4924422,5136342⟩,
  ⟨4923112,5135078⟩,
  ⟨4921805,5133818⟩,
  ⟨4920503,5132561⟩,
  ⟨4919205,5131309⟩,
  ⟨4917910,5130060⟩,
  ⟨4916620,5128816⟩,
  ⟨4915333,5127575⟩,
  ⟨4914051,5126338⟩,
  ⟨4912772,5125104⟩,
  ⟨4911497,5123875⟩,
  ⟨4910226,5122649⟩,
  ⟨4908958,5121427⟩,
  ⟨4907695,5120208⟩,
  ⟨4906435,5118994⟩,
  ⟨4905179,5117782⟩,
  ⟨4903927,5116575⟩,
  ⟨4902678,5115371⟩,
  ⟨4901433,5114170⟩,
  ⟨4900192,5112974⟩,
  ⟨4898954,5111780⟩,
  ⟨4897720,5110590⟩,
  ⟨4896490,5109404⟩
]

theorem screenA114500Block00288_00320 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00288 screenA114500Boundary00320 screenA114500Rows00288_00320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 288 screenA114500Rows00288_00320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows00320_00352 : List CellEndpoint := [
  ⟨4895263,5108221⟩,
  ⟨4894039,5107042⟩,
  ⟨4892819,5105866⟩,
  ⟨4891603,5104693⟩,
  ⟨4890390,5103524⟩,
  ⟨4889180,5102358⟩,
  ⟨4887974,5101195⟩,
  ⟨4886771,5100036⟩,
  ⟨4885572,5098880⟩,
  ⟨4884376,5097727⟩,
  ⟨4883184,5096577⟩,
  ⟨4881994,5095431⟩,
  ⟨4880808,5094288⟩,
  ⟨4879626,5093148⟩,
  ⟨4878446,5092012⟩,
  ⟨4877270,5090878⟩,
  ⟨4876097,5089748⟩,
  ⟨4874927,5088621⟩,
  ⟨4873761,5087497⟩,
  ⟨4872598,5086376⟩,
  ⟨4871437,5085258⟩,
  ⟨4870280,5084143⟩,
  ⟨4869126,5083031⟩,
  ⟨4867976,5081922⟩,
  ⟨4866828,5080816⟩,
  ⟨4865683,5079714⟩,
  ⟨4864542,5078614⟩,
  ⟨4863403,5077517⟩,
  ⟨4862268,5076423⟩,
  ⟨4861135,5075332⟩,
  ⟨4860006,5074244⟩,
  ⟨4858879,5073158⟩
]

theorem screenA114500Block00320_00352 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00320 screenA114500Boundary00352 screenA114500Rows00320_00352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 320 screenA114500Rows00320_00352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows00352_00384 : List CellEndpoint := [
  ⟨4857755,5072076⟩,
  ⟨4856635,5070996⟩,
  ⟨4855517,5069920⟩,
  ⟨4854402,5068846⟩,
  ⟨4853290,5067775⟩,
  ⟨4852181,5066706⟩,
  ⟨4851075,5065641⟩,
  ⟨4849972,5064578⟩,
  ⟨4848871,5063518⟩,
  ⟨4847773,5062461⟩,
  ⟨4846678,5061406⟩,
  ⟨4845586,5060355⟩,
  ⟨4844497,5059306⟩,
  ⟨4843410,5058259⟩,
  ⟨4842326,5057215⟩,
  ⟨4841245,5056174⟩,
  ⟨4840167,5055136⟩,
  ⟨4839091,5054100⟩,
  ⟨4838018,5053066⟩,
  ⟨4836947,5052036⟩,
  ⟨4835880,5051008⟩,
  ⟨4834814,5049982⟩,
  ⟨4833752,5048959⟩,
  ⟨4832692,5047939⟩,
  ⟨4831635,5046921⟩,
  ⟨4830580,5045905⟩,
  ⟨4829528,5044892⟩,
  ⟨4828478,5043882⟩,
  ⟨4827431,5042874⟩,
  ⟨4826387,5041868⟩,
  ⟨4825345,5040865⟩,
  ⟨4824306,5039865⟩
]

theorem screenA114500Block00352_00384 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00352 screenA114500Boundary00384 screenA114500Rows00352_00384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 352 screenA114500Rows00352_00384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows00384_00416 : List CellEndpoint := [
  ⟨4823269,5038867⟩,
  ⟨4822234,5037871⟩,
  ⟨4821202,5036877⟩,
  ⟨4820173,5035886⟩,
  ⟨4819146,5034898⟩,
  ⟨4818121,5033912⟩,
  ⟨4817099,5032928⟩,
  ⟨4816079,5031946⟩,
  ⟨4815061,5030967⟩,
  ⟨4814046,5029990⟩,
  ⟨4813034,5029015⟩,
  ⟨4812023,5028043⟩,
  ⟨4811015,5027073⟩,
  ⟨4810010,5026105⟩,
  ⟨4809007,5025140⟩,
  ⟨4808006,5024177⟩,
  ⟨4807007,5023216⟩,
  ⟨4806011,5022257⟩,
  ⟨4805017,5021300⟩,
  ⟨4804025,5020346⟩,
  ⟨4803035,5019394⟩,
  ⟨4802048,5018444⟩,
  ⟨4801063,5017496⟩,
  ⟨4800080,5016550⟩,
  ⟨4799100,5015607⟩,
  ⟨4798121,5014666⟩,
  ⟨4797145,5013726⟩,
  ⟨4796171,5012789⟩,
  ⟨4795199,5011854⟩,
  ⟨4794230,5010922⟩,
  ⟨4793262,5009991⟩,
  ⟨4792297,5009062⟩
]

theorem screenA114500Block00384_00416 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00384 screenA114500Boundary00416 screenA114500Rows00384_00416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 384 screenA114500Rows00384_00416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows00416_00448 : List CellEndpoint := [
  ⟨4791333,5008136⟩,
  ⟨4790372,5007211⟩,
  ⟨4789413,5006289⟩,
  ⟨4788457,5005368⟩,
  ⟨4787502,5004450⟩,
  ⟨4786549,5003533⟩,
  ⟨4785599,5002619⟩,
  ⟨4784650,5001707⟩,
  ⟨4783704,5000796⟩,
  ⟨4782759,4999888⟩,
  ⟨4781817,4998982⟩,
  ⟨4780877,4998077⟩,
  ⟨4779938,4997175⟩,
  ⟨4779002,4996274⟩,
  ⟨4778068,4995376⟩,
  ⟨4777135,4994479⟩,
  ⟨4776205,4993585⟩,
  ⟨4775277,4992692⟩,
  ⟨4774350,4991801⟩,
  ⟨4773426,4990912⟩,
  ⟨4772504,4990025⟩,
  ⟨4771583,4989140⟩,
  ⟨4770665,4988257⟩,
  ⟨4769748,4987375⟩,
  ⟨4768833,4986496⟩,
  ⟨4767920,4985618⟩,
  ⟨4767010,4984742⟩,
  ⟨4766101,4983868⟩,
  ⟨4765193,4982996⟩,
  ⟨4764288,4982126⟩,
  ⟨4763385,4981257⟩,
  ⟨4762483,4980390⟩
]

theorem screenA114500Block00416_00448 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00416 screenA114500Boundary00448 screenA114500Rows00416_00448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 416 screenA114500Rows00416_00448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows00448_00480 : List CellEndpoint := [
  ⟨4761584,4979525⟩,
  ⟨4760686,4978662⟩,
  ⟨4759790,4977801⟩,
  ⟨4758896,4976941⟩,
  ⟨4758003,4976083⟩,
  ⟨4757113,4975227⟩,
  ⟨4756224,4974373⟩,
  ⟨4755337,4973520⟩,
  ⟨4754452,4972670⟩,
  ⟨4753569,4971820⟩,
  ⟨4752687,4970973⟩,
  ⟨4751807,4970127⟩,
  ⟨4750929,4969283⟩,
  ⟨4750053,4968441⟩,
  ⟨4749178,4967601⟩,
  ⟨4748306,4966762⟩,
  ⟨4747435,4965924⟩,
  ⟨4746565,4965089⟩,
  ⟨4745698,4964255⟩,
  ⟨4744832,4963423⟩,
  ⟨4743967,4962592⟩,
  ⟨4743105,4961763⟩,
  ⟨4742244,4960936⟩,
  ⟨4741385,4960110⟩,
  ⟨4740527,4959286⟩,
  ⟨4739672,4958464⟩,
  ⟨4738817,4957643⟩,
  ⟨4737965,4956824⟩,
  ⟨4737114,4956006⟩,
  ⟨4736265,4955190⟩,
  ⟨4735417,4954376⟩,
  ⟨4734571,4953563⟩
]

theorem screenA114500Block00448_00480 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00448 screenA114500Boundary00480 screenA114500Rows00448_00480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 448 screenA114500Rows00448_00480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows00480_00512 : List CellEndpoint := [
  ⟨4733727,4952752⟩,
  ⟨4732884,4951942⟩,
  ⟨4732043,4951134⟩,
  ⟨4731204,4950327⟩,
  ⟨4730366,4949522⟩,
  ⟨4729529,4948718⟩,
  ⟨4728695,4947916⟩,
  ⟨4727862,4947116⟩,
  ⟨4727030,4946317⟩,
  ⟨4726200,4945520⟩,
  ⟨4725371,4944724⟩,
  ⟨4724545,4943929⟩,
  ⟨4723719,4943136⟩,
  ⟨4722895,4942345⟩,
  ⟨4722073,4941555⟩,
  ⟨4721252,4940767⟩,
  ⟨4720433,4939980⟩,
  ⟨4719615,4939194⟩,
  ⟨4718799,4938410⟩,
  ⟨4717984,4937627⟩,
  ⟨4717171,4936846⟩,
  ⟨4716359,4936067⟩,
  ⟨4715549,4935288⟩,
  ⟨4714740,4934511⟩,
  ⟨4713933,4933736⟩,
  ⟨4713127,4932962⟩,
  ⟨4712323,4932190⟩,
  ⟨4711520,4931418⟩,
  ⟨4710719,4930649⟩,
  ⟨4709919,4929880⟩,
  ⟨4709120,4929113⟩,
  ⟨4708323,4928348⟩
]

theorem screenA114500Block00480_00512 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00480 screenA114500Boundary00512 screenA114500Rows00480_00512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 480 screenA114500Rows00480_00512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows00000_00064 : List CellEndpoint := screenA114500Rows00000_00032++screenA114500Rows00032_00064
theorem screenA114500Block00000_00064 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00000 screenA114500Boundary00064 screenA114500Rows00000_00064 :=
  screenA114500Block00000_00032.append screenA114500Block00032_00064

def screenA114500Rows00064_00128 : List CellEndpoint := screenA114500Rows00064_00096++screenA114500Rows00096_00128
theorem screenA114500Block00064_00128 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00064 screenA114500Boundary00128 screenA114500Rows00064_00128 :=
  screenA114500Block00064_00096.append screenA114500Block00096_00128

def screenA114500Rows00000_00128 : List CellEndpoint := screenA114500Rows00000_00064++screenA114500Rows00064_00128
theorem screenA114500Block00000_00128 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00000 screenA114500Boundary00128 screenA114500Rows00000_00128 :=
  screenA114500Block00000_00064.append screenA114500Block00064_00128

def screenA114500Rows00128_00192 : List CellEndpoint := screenA114500Rows00128_00160++screenA114500Rows00160_00192
theorem screenA114500Block00128_00192 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00128 screenA114500Boundary00192 screenA114500Rows00128_00192 :=
  screenA114500Block00128_00160.append screenA114500Block00160_00192

def screenA114500Rows00192_00256 : List CellEndpoint := screenA114500Rows00192_00224++screenA114500Rows00224_00256
theorem screenA114500Block00192_00256 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00192 screenA114500Boundary00256 screenA114500Rows00192_00256 :=
  screenA114500Block00192_00224.append screenA114500Block00224_00256

def screenA114500Rows00128_00256 : List CellEndpoint := screenA114500Rows00128_00192++screenA114500Rows00192_00256
theorem screenA114500Block00128_00256 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00128 screenA114500Boundary00256 screenA114500Rows00128_00256 :=
  screenA114500Block00128_00192.append screenA114500Block00192_00256

def screenA114500Rows00000_00256 : List CellEndpoint := screenA114500Rows00000_00128++screenA114500Rows00128_00256
theorem screenA114500Block00000_00256 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00000 screenA114500Boundary00256 screenA114500Rows00000_00256 :=
  screenA114500Block00000_00128.append screenA114500Block00128_00256

def screenA114500Rows00256_00320 : List CellEndpoint := screenA114500Rows00256_00288++screenA114500Rows00288_00320
theorem screenA114500Block00256_00320 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00256 screenA114500Boundary00320 screenA114500Rows00256_00320 :=
  screenA114500Block00256_00288.append screenA114500Block00288_00320

def screenA114500Rows00320_00384 : List CellEndpoint := screenA114500Rows00320_00352++screenA114500Rows00352_00384
theorem screenA114500Block00320_00384 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00320 screenA114500Boundary00384 screenA114500Rows00320_00384 :=
  screenA114500Block00320_00352.append screenA114500Block00352_00384

def screenA114500Rows00256_00384 : List CellEndpoint := screenA114500Rows00256_00320++screenA114500Rows00320_00384
theorem screenA114500Block00256_00384 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00256 screenA114500Boundary00384 screenA114500Rows00256_00384 :=
  screenA114500Block00256_00320.append screenA114500Block00320_00384

def screenA114500Rows00384_00448 : List CellEndpoint := screenA114500Rows00384_00416++screenA114500Rows00416_00448
theorem screenA114500Block00384_00448 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00384 screenA114500Boundary00448 screenA114500Rows00384_00448 :=
  screenA114500Block00384_00416.append screenA114500Block00416_00448

def screenA114500Rows00448_00512 : List CellEndpoint := screenA114500Rows00448_00480++screenA114500Rows00480_00512
theorem screenA114500Block00448_00512 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00448 screenA114500Boundary00512 screenA114500Rows00448_00512 :=
  screenA114500Block00448_00480.append screenA114500Block00480_00512

def screenA114500Rows00384_00512 : List CellEndpoint := screenA114500Rows00384_00448++screenA114500Rows00448_00512
theorem screenA114500Block00384_00512 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00384 screenA114500Boundary00512 screenA114500Rows00384_00512 :=
  screenA114500Block00384_00448.append screenA114500Block00448_00512

def screenA114500Rows00256_00512 : List CellEndpoint := screenA114500Rows00256_00384++screenA114500Rows00384_00512
theorem screenA114500Block00256_00512 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00256 screenA114500Boundary00512 screenA114500Rows00256_00512 :=
  screenA114500Block00256_00384.append screenA114500Block00384_00512

def screenA114500Rows00000_00512 : List CellEndpoint := screenA114500Rows00000_00256++screenA114500Rows00256_00512
theorem screenA114500Block00000_00512 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00000 screenA114500Boundary00512 screenA114500Rows00000_00512 :=
  screenA114500Block00000_00256.append screenA114500Block00256_00512

end V8.RealModel.ScreenGrid
