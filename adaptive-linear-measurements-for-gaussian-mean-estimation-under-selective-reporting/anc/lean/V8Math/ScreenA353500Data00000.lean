import V8Math.ScreenA353500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA353500Rows00000_00032 : List CellEndpoint := [
  ⟨6982857,8000000⟩,
  ⟨6785489,7135538⟩,
  ⟨6667435,6942348⟩,
  ⟨6582444,6826901⟩,
  ⟨6515788,6743840⟩,
  ⟨6460838,6678729⟩,
  ⟨6414027,6625074⟩,
  ⟨6373211,6579383⟩,
  ⟨6337001,6539556⟩,
  ⟨6304441,6504232⟩,
  ⟨6274849,6472477⟩,
  ⟨6247716,6443622⟩,
  ⟨6222656,6417172⟩,
  ⟨6199369,6392747⟩,
  ⟨6177613,6370054⟩,
  ⟨6157196,6348857⟩,
  ⟨6137958,6328967⟩,
  ⟨6119767,6310229⟩,
  ⟨6102513,6292514⟩,
  ⟨6086100,6275712⟩,
  ⟨6070450,6259733⟩,
  ⟨6055491,6244497⟩,
  ⟨6041165,6229938⟩,
  ⟨6027418,6215995⟩,
  ⟨6014205,6202617⟩,
  ⟨6001483,6189760⟩,
  ⟨5989218,6177383⟩,
  ⟨5977376,6165451⟩,
  ⟨5965929,6153932⟩,
  ⟨5954849,6142798⟩,
  ⟨5944115,6132023⟩,
  ⟨5933703,6121585⟩
]

theorem screenA353500Block00000_00032 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00000 screenA353500Boundary00032 screenA353500Rows00000_00032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 0 screenA353500Rows00000_00032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows00032_00064 : List CellEndpoint := [
  ⟨5923596,6111461⟩,
  ⟨5913774,6101634⟩,
  ⟨5904223,6092085⟩,
  ⟨5894926,6082800⟩,
  ⟨5885871,6073764⟩,
  ⟨5877045,6064963⟩,
  ⟨5868436,6056384⟩,
  ⟨5860033,6048018⟩,
  ⟨5851826,6039853⟩,
  ⟨5843807,6031879⟩,
  ⟨5835967,6024088⟩,
  ⟨5828297,6016471⟩,
  ⟨5820790,6009020⟩,
  ⟨5813439,6001728⟩,
  ⟨5806238,5994588⟩,
  ⟨5799181,5987594⟩,
  ⟨5792261,5980739⟩,
  ⟨5785473,5974019⟩,
  ⟨5778812,5967428⟩,
  ⟨5772273,5960960⟩,
  ⟨5765853,5954611⟩,
  ⟨5759545,5948377⟩,
  ⟨5753347,5942254⟩,
  ⟨5747255,5936237⟩,
  ⟨5741264,5930323⟩,
  ⟨5735372,5924508⟩,
  ⟨5729575,5918789⟩,
  ⟨5723870,5913162⟩,
  ⟨5718254,5907626⟩,
  ⟨5712724,5902176⟩,
  ⟨5707278,5896809⟩,
  ⟨5701913,5891525⟩
]

theorem screenA353500Block00032_00064 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00032 screenA353500Boundary00064 screenA353500Rows00032_00064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 32 screenA353500Rows00032_00064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows00064_00096 : List CellEndpoint := [
  ⟨5696626,5886319⟩,
  ⟨5691415,5881189⟩,
  ⟨5686279,5876134⟩,
  ⟨5681214,5871150⟩,
  ⟨5676219,5866237⟩,
  ⟨5671291,5861391⟩,
  ⟨5666430,5856612⟩,
  ⟨5661633,5851896⟩,
  ⟨5656898,5847243⟩,
  ⟨5652224,5842651⟩,
  ⟨5647609,5838118⟩,
  ⟨5643052,5833642⟩,
  ⟨5638551,5829223⟩,
  ⟨5634104,5824858⟩,
  ⟨5629711,5820547⟩,
  ⟨5625370,5816287⟩,
  ⟨5621080,5812078⟩,
  ⟨5616840,5807919⟩,
  ⟨5612648,5803808⟩,
  ⟨5608503,5799744⟩,
  ⟨5604405,5795726⟩,
  ⟨5600351,5791752⟩,
  ⟨5596342,5787823⟩,
  ⟨5592376,5783937⟩,
  ⟨5588452,5780093⟩,
  ⟨5584569,5776290⟩,
  ⟨5580727,5772527⟩,
  ⟨5576924,5768803⟩,
  ⟨5573160,5765118⟩,
  ⟨5569434,5761470⟩,
  ⟨5565745,5757859⟩,
  ⟨5562093,5754285⟩
]

theorem screenA353500Block00064_00096 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00064 screenA353500Boundary00096 screenA353500Rows00064_00096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 64 screenA353500Rows00064_00096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows00096_00128 : List CellEndpoint := [
  ⟨5558476,5750745⟩,
  ⟨5554894,5747241⟩,
  ⟨5551346,5743770⟩,
  ⟨5547831,5740333⟩,
  ⟨5544350,5736928⟩,
  ⟨5540901,5733555⟩,
  ⟨5537483,5730214⟩,
  ⟨5534097,5726903⟩,
  ⟨5530741,5723622⟩,
  ⟨5527415,5720372⟩,
  ⟨5524118,5717150⟩,
  ⟨5520850,5713957⟩,
  ⟨5517611,5710792⟩,
  ⟨5514399,5707654⟩,
  ⟨5511215,5704543⟩,
  ⟨5508057,5701459⟩,
  ⟨5504926,5698402⟩,
  ⟨5501821,5695369⟩,
  ⟨5498741,5692362⟩,
  ⟨5495686,5689380⟩,
  ⟨5492656,5686422⟩,
  ⟨5489650,5683488⟩,
  ⟨5486668,5680578⟩,
  ⟨5483710,5677691⟩,
  ⟨5480774,5674826⟩,
  ⟨5477861,5671984⟩,
  ⟨5474971,5669164⟩,
  ⟨5472103,5666366⟩,
  ⟨5469256,5663589⟩,
  ⟨5466430,5660833⟩,
  ⟨5463626,5658098⟩,
  ⟨5460842,5655384⟩
]

theorem screenA353500Block00096_00128 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00096 screenA353500Boundary00128 screenA353500Rows00096_00128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 96 screenA353500Rows00096_00128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows00128_00160 : List CellEndpoint := [
  ⟨5458078,5652689⟩,
  ⟨5455335,5650014⟩,
  ⟨5452611,5647359⟩,
  ⟨5449907,5644722⟩,
  ⟨5447222,5642105⟩,
  ⟨5444555,5639506⟩,
  ⟨5441908,5636926⟩,
  ⟨5439278,5634363⟩,
  ⟨5436667,5631819⟩,
  ⟨5434074,5629292⟩,
  ⟨5431498,5626782⟩,
  ⟨5428939,5624290⟩,
  ⟨5426398,5621814⟩,
  ⟨5423873,5619355⟩,
  ⟨5421365,5616912⟩,
  ⟨5418874,5614486⟩,
  ⟨5416398,5612075⟩,
  ⟨5413939,5609680⟩,
  ⟨5411495,5607301⟩,
  ⟨5409067,5604937⟩,
  ⟨5406654,5602588⟩,
  ⟨5404256,5600254⟩,
  ⟨5401874,5597934⟩,
  ⟨5399506,5595629⟩,
  ⟨5397152,5593339⟩,
  ⟨5394813,5591062⟩,
  ⟨5392488,5588800⟩,
  ⟨5390177,5586551⟩,
  ⟨5387880,5584316⟩,
  ⟨5385597,5582094⟩,
  ⟨5383327,5579886⟩,
  ⟨5381071,5577691⟩
]

theorem screenA353500Block00128_00160 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00128 screenA353500Boundary00160 screenA353500Rows00128_00160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 128 screenA353500Rows00128_00160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows00160_00192 : List CellEndpoint := [
  ⟨5378827,5575508⟩,
  ⟨5376597,5573339⟩,
  ⟨5374380,5571182⟩,
  ⟨5372175,5569038⟩,
  ⟨5369983,5566906⟩,
  ⟨5367803,5564786⟩,
  ⟨5365636,5562678⟩,
  ⟨5363480,5560582⟩,
  ⟨5361337,5558498⟩,
  ⟨5359205,5556426⟩,
  ⟨5357086,5554365⟩,
  ⟨5354977,5552315⟩,
  ⟨5352880,5550277⟩,
  ⟨5350795,5548250⟩,
  ⟨5348721,5546233⟩,
  ⟨5346658,5544228⟩,
  ⟨5344605,5542234⟩,
  ⟨5342564,5540250⟩,
  ⟨5340533,5538276⟩,
  ⟨5338513,5536313⟩,
  ⟨5336503,5534360⟩,
  ⟨5334504,5532418⟩,
  ⟨5332515,5530485⟩,
  ⟨5330536,5528563⟩,
  ⟨5328567,5526650⟩,
  ⟨5326608,5524747⟩,
  ⟨5324659,5522853⟩,
  ⟨5322720,5520970⟩,
  ⟨5320790,5519095⟩,
  ⟨5318870,5517230⟩,
  ⟨5316959,5515375⟩,
  ⟨5315058,5513528⟩
]

theorem screenA353500Block00160_00192 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00160 screenA353500Boundary00192 screenA353500Rows00160_00192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 160 screenA353500Rows00160_00192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows00192_00224 : List CellEndpoint := [
  ⟨5313166,5511690⟩,
  ⟨5311283,5509862⟩,
  ⟨5309409,5508042⟩,
  ⟨5307544,5506231⟩,
  ⟨5305688,5504429⟩,
  ⟨5303840,5502636⟩,
  ⟨5302002,5500851⟩,
  ⟨5300172,5499074⟩,
  ⟨5298350,5497306⟩,
  ⟨5296537,5495546⟩,
  ⟨5294733,5493794⟩,
  ⟨5292936,5492051⟩,
  ⟨5291148,5490315⟩,
  ⟨5289368,5488588⟩,
  ⟨5287596,5486868⟩,
  ⟨5285832,5485156⟩,
  ⟨5284076,5483452⟩,
  ⟨5282328,5481756⟩,
  ⟨5280588,5480067⟩,
  ⟨5278855,5478385⟩,
  ⟨5277130,5476712⟩,
  ⟨5275412,5475045⟩,
  ⟨5273702,5473386⟩,
  ⟨5272000,5471734⟩,
  ⟨5270304,5470090⟩,
  ⟨5268616,5468452⟩,
  ⟨5266936,5466822⟩,
  ⟨5265262,5465199⟩,
  ⟨5263596,5463582⟩,
  ⟨5261936,5461972⟩,
  ⟨5260284,5460370⟩,
  ⟨5258638,5458774⟩
]

theorem screenA353500Block00192_00224 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00192 screenA353500Boundary00224 screenA353500Rows00192_00224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 192 screenA353500Rows00192_00224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows00224_00256 : List CellEndpoint := [
  ⟨5256999,5457184⟩,
  ⟨5255367,5455602⟩,
  ⟨5253742,5454026⟩,
  ⟨5252123,5452456⟩,
  ⟨5250511,5450893⟩,
  ⟨5248906,5449337⟩,
  ⟨5247307,5447786⟩,
  ⟨5245715,5446242⟩,
  ⟨5244129,5444705⟩,
  ⟨5242549,5443173⟩,
  ⟨5240976,5441648⟩,
  ⟨5239409,5440129⟩,
  ⟨5237848,5438616⟩,
  ⟨5236293,5437108⟩,
  ⟨5234744,5435607⟩,
  ⟨5233201,5434112⟩,
  ⟨5231665,5432622⟩,
  ⟨5230134,5431139⟩,
  ⟨5228609,5429661⟩,
  ⟨5227090,5428189⟩,
  ⟨5225577,5426722⟩,
  ⟨5224069,5425262⟩,
  ⟨5222568,5423806⟩,
  ⟨5221072,5422357⟩,
  ⟨5219581,5420912⟩,
  ⟨5218096,5419474⟩,
  ⟨5216617,5418040⟩,
  ⟨5215143,5416612⟩,
  ⟨5213675,5415190⟩,
  ⟨5212212,5413772⟩,
  ⟨5210754,5412360⟩,
  ⟨5209302,5410953⟩
]

theorem screenA353500Block00224_00256 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00224 screenA353500Boundary00256 screenA353500Rows00224_00256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 224 screenA353500Rows00224_00256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows00256_00288 : List CellEndpoint := [
  ⟨5207855,5409551⟩,
  ⟨5206413,5408155⟩,
  ⟨5204976,5406763⟩,
  ⟨5203545,5405377⟩,
  ⟨5202119,5403995⟩,
  ⟨5200697,5402618⟩,
  ⟨5199281,5401247⟩,
  ⟨5197870,5399880⟩,
  ⟨5196464,5398518⟩,
  ⟨5195063,5397161⟩,
  ⟨5193666,5395809⟩,
  ⟨5192275,5394462⟩,
  ⟨5190888,5393119⟩,
  ⟨5189507,5391781⟩,
  ⟨5188130,5390447⟩,
  ⟨5186757,5389119⟩,
  ⟨5185390,5387795⟩,
  ⟨5184027,5386475⟩,
  ⟨5182669,5385160⟩,
  ⟨5181315,5383849⟩,
  ⟨5179966,5382543⟩,
  ⟨5178621,5381241⟩,
  ⟨5177281,5379944⟩,
  ⟨5175945,5378651⟩,
  ⟨5174614,5377362⟩,
  ⟨5173287,5376078⟩,
  ⟨5171965,5374798⟩,
  ⟨5170647,5373522⟩,
  ⟨5169333,5372251⟩,
  ⟨5168024,5370983⟩,
  ⟨5166719,5369720⟩,
  ⟨5165418,5368461⟩
]

theorem screenA353500Block00256_00288 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00256 screenA353500Boundary00288 screenA353500Rows00256_00288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 256 screenA353500Rows00256_00288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows00288_00320 : List CellEndpoint := [
  ⟨5164121,5367206⟩,
  ⟨5162828,5365955⟩,
  ⟨5161540,5364708⟩,
  ⟨5160256,5363465⟩,
  ⟨5158975,5362226⟩,
  ⟨5157699,5360991⟩,
  ⟨5156427,5359760⟩,
  ⟨5155159,5358533⟩,
  ⟨5153895,5357310⟩,
  ⟨5152635,5356091⟩,
  ⟨5151379,5354875⟩,
  ⟨5150126,5353664⟩,
  ⟨5148878,5352456⟩,
  ⟨5147633,5351252⟩,
  ⟨5146393,5350051⟩,
  ⟨5145156,5348855⟩,
  ⟨5143923,5347662⟩,
  ⟨5142693,5346473⟩,
  ⟨5141468,5345287⟩,
  ⟨5140246,5344105⟩,
  ⟨5139028,5342927⟩,
  ⟨5137813,5341752⟩,
  ⟨5136602,5340580⟩,
  ⟨5135395,5339413⟩,
  ⟨5134191,5338248⟩,
  ⟨5132991,5337088⟩,
  ⟨5131794,5335930⟩,
  ⟨5130601,5334777⟩,
  ⟨5129412,5333626⟩,
  ⟨5128226,5332479⟩,
  ⟨5127043,5331336⟩,
  ⟨5125864,5330195⟩
]

theorem screenA353500Block00288_00320 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00288 screenA353500Boundary00320 screenA353500Rows00288_00320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 288 screenA353500Rows00288_00320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows00320_00352 : List CellEndpoint := [
  ⟨5124688,5329058⟩,
  ⟨5123516,5327925⟩,
  ⟨5122347,5326795⟩,
  ⟨5121182,5325668⟩,
  ⟨5120020,5324544⟩,
  ⟨5118861,5323423⟩,
  ⟨5117705,5322306⟩,
  ⟨5116553,5321192⟩,
  ⟨5115404,5320081⟩,
  ⟨5114258,5318973⟩,
  ⟨5113116,5317869⟩,
  ⟨5111976,5316767⟩,
  ⟨5110840,5315669⟩,
  ⟨5109707,5314573⟩,
  ⟨5108577,5313481⟩,
  ⟨5107451,5312392⟩,
  ⟨5106327,5311306⟩,
  ⟨5105207,5310223⟩,
  ⟨5104089,5309143⟩,
  ⟨5102975,5308066⟩,
  ⟨5101864,5306992⟩,
  ⟨5100756,5305920⟩,
  ⟨5099650,5304852⟩,
  ⟨5098548,5303787⟩,
  ⟨5097449,5302724⟩,
  ⟨5096353,5301665⟩,
  ⟨5095259,5300608⟩,
  ⟨5094169,5299554⟩,
  ⟨5093081,5298503⟩,
  ⟨5091997,5297455⟩,
  ⟨5090915,5296410⟩,
  ⟨5089836,5295367⟩
]

theorem screenA353500Block00320_00352 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00320 screenA353500Boundary00352 screenA353500Rows00320_00352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 320 screenA353500Rows00320_00352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows00352_00384 : List CellEndpoint := [
  ⟨5088760,5294328⟩,
  ⟨5087687,5293291⟩,
  ⟨5086617,5292256⟩,
  ⟨5085549,5291225⟩,
  ⟨5084484,5290196⟩,
  ⟨5083422,5289170⟩,
  ⟨5082363,5288146⟩,
  ⟨5081306,5287125⟩,
  ⟨5080253,5286107⟩,
  ⟨5079202,5285092⟩,
  ⟨5078153,5284079⟩,
  ⟨5077108,5283069⟩,
  ⟨5076064,5282061⟩,
  ⟨5075024,5281056⟩,
  ⟨5073986,5280053⟩,
  ⟨5072951,5279054⟩,
  ⟨5071919,5278056⟩,
  ⟨5070889,5277061⟩,
  ⟨5069862,5276069⟩,
  ⟨5068837,5275079⟩,
  ⟨5067815,5274092⟩,
  ⟨5066795,5273107⟩,
  ⟨5065778,5272124⟩,
  ⟨5064763,5271144⟩,
  ⟨5063751,5270167⟩,
  ⟨5062742,5269192⟩,
  ⟨5061735,5268219⟩,
  ⟨5060730,5267249⟩,
  ⟨5059728,5266281⟩,
  ⟨5058728,5265315⟩,
  ⟨5057731,5264352⟩,
  ⟨5056736,5263391⟩
]

theorem screenA353500Block00352_00384 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00352 screenA353500Boundary00384 screenA353500Rows00352_00384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 352 screenA353500Rows00352_00384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows00384_00416 : List CellEndpoint := [
  ⟨5055743,5262433⟩,
  ⟨5054753,5261477⟩,
  ⟨5053765,5260523⟩,
  ⟨5052780,5259572⟩,
  ⟨5051797,5258622⟩,
  ⟨5050817,5257675⟩,
  ⟨5049838,5256731⟩,
  ⟨5048862,5255788⟩,
  ⟨5047889,5254848⟩,
  ⟨5046917,5253910⟩,
  ⟨5045948,5252975⟩,
  ⟨5044981,5252041⟩,
  ⟨5044017,5251110⟩,
  ⟨5043054,5250181⟩,
  ⟨5042094,5249254⟩,
  ⟨5041137,5248329⟩,
  ⟨5040181,5247407⟩,
  ⟨5039228,5246486⟩,
  ⟨5038276,5245568⟩,
  ⟨5037327,5244652⟩,
  ⟨5036381,5243738⟩,
  ⟨5035436,5242826⟩,
  ⟨5034494,5241916⟩,
  ⟨5033553,5241009⟩,
  ⟨5032615,5240103⟩,
  ⟨5031679,5239199⟩,
  ⟨5030745,5238298⟩,
  ⟨5029813,5237399⟩,
  ⟨5028883,5236501⟩,
  ⟨5027956,5235606⟩,
  ⟨5027030,5234712⟩,
  ⟨5026107,5233821⟩
]

theorem screenA353500Block00384_00416 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00384 screenA353500Boundary00416 screenA353500Rows00384_00416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 384 screenA353500Rows00384_00416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows00416_00448 : List CellEndpoint := [
  ⟨5025185,5232932⟩,
  ⟨5024266,5232044⟩,
  ⟨5023349,5231159⟩,
  ⟨5022433,5230276⟩,
  ⟨5021520,5229394⟩,
  ⟨5020609,5228515⟩,
  ⟨5019699,5227637⟩,
  ⟨5018792,5226762⟩,
  ⟨5017887,5225888⟩,
  ⟨5016983,5225017⟩,
  ⟨5016082,5224147⟩,
  ⟨5015183,5223279⟩,
  ⟨5014285,5222413⟩,
  ⟨5013390,5221549⟩,
  ⟨5012496,5220687⟩,
  ⟨5011604,5219826⟩,
  ⟨5010715,5218968⟩,
  ⟨5009827,5218111⟩,
  ⟨5008941,5217256⟩,
  ⟨5008057,5216403⟩,
  ⟨5007175,5215552⟩,
  ⟨5006294,5214703⟩,
  ⟨5005416,5213855⟩,
  ⟨5004539,5213010⟩,
  ⟨5003665,5212166⟩,
  ⟨5002792,5211324⟩,
  ⟨5001921,5210483⟩,
  ⟨5001051,5209645⟩,
  ⟨5000184,5208808⟩,
  ⟨4999318,5207973⟩,
  ⟨4998455,5207140⟩,
  ⟨4997593,5206308⟩
]

theorem screenA353500Block00416_00448 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00416 screenA353500Boundary00448 screenA353500Rows00416_00448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 416 screenA353500Rows00416_00448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows00448_00480 : List CellEndpoint := [
  ⟨4996732,5205478⟩,
  ⟨4995874,5204650⟩,
  ⟨4995017,5203824⟩,
  ⟨4994162,5202999⟩,
  ⟨4993309,5202176⟩,
  ⟨4992458,5201355⟩,
  ⟨4991608,5200535⟩,
  ⟨4990760,5199718⟩,
  ⟨4989914,5198901⟩,
  ⟨4989069,5198087⟩,
  ⟨4988226,5197274⟩,
  ⟨4987385,5196463⟩,
  ⟨4986546,5195653⟩,
  ⟨4985708,5194845⟩,
  ⟨4984872,5194039⟩,
  ⟨4984038,5193234⟩,
  ⟨4983205,5192431⟩,
  ⟨4982374,5191630⟩,
  ⟨4981544,5190830⟩,
  ⟨4980717,5190032⟩,
  ⟨4979890,5189235⟩,
  ⟨4979066,5188440⟩,
  ⟨4978243,5187646⟩,
  ⟨4977422,5186855⟩,
  ⟨4976602,5186064⟩,
  ⟨4975784,5185275⟩,
  ⟨4974968,5184488⟩,
  ⟨4974153,5183703⟩,
  ⟨4973340,5182918⟩,
  ⟨4972528,5182136⟩,
  ⟨4971718,5181355⟩,
  ⟨4970909,5180575⟩
]

theorem screenA353500Block00448_00480 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00448 screenA353500Boundary00480 screenA353500Rows00448_00480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 448 screenA353500Rows00448_00480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows00480_00512 : List CellEndpoint := [
  ⟨4970102,5179797⟩,
  ⟨4969297,5179021⟩,
  ⟨4968493,5178246⟩,
  ⟨4967691,5177472⟩,
  ⟨4966890,5176700⟩,
  ⟨4966091,5175930⟩,
  ⟨4965293,5175160⟩,
  ⟨4964497,5174393⟩,
  ⟨4963702,5173627⟩,
  ⟨4962909,5172862⟩,
  ⟨4962117,5172099⟩,
  ⟨4961327,5171337⟩,
  ⟨4960538,5170577⟩,
  ⟨4959751,5169818⟩,
  ⟨4958965,5169061⟩,
  ⟨4958181,5168305⟩,
  ⟨4957398,5167550⟩,
  ⟨4956617,5166797⟩,
  ⟨4955837,5166045⟩,
  ⟨4955058,5165295⟩,
  ⟨4954281,5164546⟩,
  ⟨4953506,5163798⟩,
  ⟨4952732,5163052⟩,
  ⟨4951959,5162307⟩,
  ⟨4951188,5161564⟩,
  ⟨4950418,5160822⟩,
  ⟨4949649,5160081⟩,
  ⟨4948882,5159342⟩,
  ⟨4948116,5158604⟩,
  ⟨4947352,5157867⟩,
  ⟨4946589,5157132⟩,
  ⟨4945828,5156398⟩
]

theorem screenA353500Block00480_00512 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00480 screenA353500Boundary00512 screenA353500Rows00480_00512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 480 screenA353500Rows00480_00512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows00000_00064 : List CellEndpoint := screenA353500Rows00000_00032++screenA353500Rows00032_00064
theorem screenA353500Block00000_00064 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00000 screenA353500Boundary00064 screenA353500Rows00000_00064 :=
  screenA353500Block00000_00032.append screenA353500Block00032_00064

def screenA353500Rows00064_00128 : List CellEndpoint := screenA353500Rows00064_00096++screenA353500Rows00096_00128
theorem screenA353500Block00064_00128 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00064 screenA353500Boundary00128 screenA353500Rows00064_00128 :=
  screenA353500Block00064_00096.append screenA353500Block00096_00128

def screenA353500Rows00000_00128 : List CellEndpoint := screenA353500Rows00000_00064++screenA353500Rows00064_00128
theorem screenA353500Block00000_00128 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00000 screenA353500Boundary00128 screenA353500Rows00000_00128 :=
  screenA353500Block00000_00064.append screenA353500Block00064_00128

def screenA353500Rows00128_00192 : List CellEndpoint := screenA353500Rows00128_00160++screenA353500Rows00160_00192
theorem screenA353500Block00128_00192 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00128 screenA353500Boundary00192 screenA353500Rows00128_00192 :=
  screenA353500Block00128_00160.append screenA353500Block00160_00192

def screenA353500Rows00192_00256 : List CellEndpoint := screenA353500Rows00192_00224++screenA353500Rows00224_00256
theorem screenA353500Block00192_00256 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00192 screenA353500Boundary00256 screenA353500Rows00192_00256 :=
  screenA353500Block00192_00224.append screenA353500Block00224_00256

def screenA353500Rows00128_00256 : List CellEndpoint := screenA353500Rows00128_00192++screenA353500Rows00192_00256
theorem screenA353500Block00128_00256 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00128 screenA353500Boundary00256 screenA353500Rows00128_00256 :=
  screenA353500Block00128_00192.append screenA353500Block00192_00256

def screenA353500Rows00000_00256 : List CellEndpoint := screenA353500Rows00000_00128++screenA353500Rows00128_00256
theorem screenA353500Block00000_00256 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00000 screenA353500Boundary00256 screenA353500Rows00000_00256 :=
  screenA353500Block00000_00128.append screenA353500Block00128_00256

def screenA353500Rows00256_00320 : List CellEndpoint := screenA353500Rows00256_00288++screenA353500Rows00288_00320
theorem screenA353500Block00256_00320 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00256 screenA353500Boundary00320 screenA353500Rows00256_00320 :=
  screenA353500Block00256_00288.append screenA353500Block00288_00320

def screenA353500Rows00320_00384 : List CellEndpoint := screenA353500Rows00320_00352++screenA353500Rows00352_00384
theorem screenA353500Block00320_00384 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00320 screenA353500Boundary00384 screenA353500Rows00320_00384 :=
  screenA353500Block00320_00352.append screenA353500Block00352_00384

def screenA353500Rows00256_00384 : List CellEndpoint := screenA353500Rows00256_00320++screenA353500Rows00320_00384
theorem screenA353500Block00256_00384 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00256 screenA353500Boundary00384 screenA353500Rows00256_00384 :=
  screenA353500Block00256_00320.append screenA353500Block00320_00384

def screenA353500Rows00384_00448 : List CellEndpoint := screenA353500Rows00384_00416++screenA353500Rows00416_00448
theorem screenA353500Block00384_00448 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00384 screenA353500Boundary00448 screenA353500Rows00384_00448 :=
  screenA353500Block00384_00416.append screenA353500Block00416_00448

def screenA353500Rows00448_00512 : List CellEndpoint := screenA353500Rows00448_00480++screenA353500Rows00480_00512
theorem screenA353500Block00448_00512 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00448 screenA353500Boundary00512 screenA353500Rows00448_00512 :=
  screenA353500Block00448_00480.append screenA353500Block00480_00512

def screenA353500Rows00384_00512 : List CellEndpoint := screenA353500Rows00384_00448++screenA353500Rows00448_00512
theorem screenA353500Block00384_00512 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00384 screenA353500Boundary00512 screenA353500Rows00384_00512 :=
  screenA353500Block00384_00448.append screenA353500Block00448_00512

def screenA353500Rows00256_00512 : List CellEndpoint := screenA353500Rows00256_00384++screenA353500Rows00384_00512
theorem screenA353500Block00256_00512 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00256 screenA353500Boundary00512 screenA353500Rows00256_00512 :=
  screenA353500Block00256_00384.append screenA353500Block00384_00512

def screenA353500Rows00000_00512 : List CellEndpoint := screenA353500Rows00000_00256++screenA353500Rows00256_00512
theorem screenA353500Block00000_00512 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00000 screenA353500Boundary00512 screenA353500Rows00000_00512 :=
  screenA353500Block00000_00256.append screenA353500Block00256_00512

end V8.RealModel.ScreenGrid
