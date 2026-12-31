import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows00000_00032 : List CellEndpoint := [
  ⟨6793506,8000000⟩,
  ⟨6590699,6950191⟩,
  ⟨6469241,6751905⟩,
  ⟨6381725,6633278⟩,
  ⟨6313043,6547862⟩,
  ⟨6256392,6480866⟩,
  ⟨6208110,6425629⟩,
  ⟨6165994,6378571⟩,
  ⟨6128616,6337537⟩,
  ⟨6094996,6301131⟩,
  ⟨6064430,6268394⟩,
  ⟨6036396,6238638⟩,
  ⟨6010498,6211354⟩,
  ⟨5986425,6186154⟩,
  ⟨5963931,6162735⟩,
  ⟨5942816,6140856⟩,
  ⟨5922916,6120322⟩,
  ⟨5904096,6100973⟩,
  ⟨5886240,6082677⟩,
  ⟨5869254,6065322⟩,
  ⟨5853053,6048813⟩,
  ⟨5837565,6033070⟩,
  ⟨5822730,6018024⟩,
  ⟨5808493,6003612⟩,
  ⟨5794806,5989784⟩,
  ⟨5781627,5976491⟩,
  ⟨5768918,5963693⟩,
  ⟨5756647,5951354⟩,
  ⟨5744782,5939440⟩,
  ⟨5733298,5927923⟩,
  ⟨5722170,5916776⟩,
  ⟨5711375,5905976⟩
]

theorem screenExample100000Block00000_00032 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00000 screenExample100000Boundary00032 screenExample100000Rows00000_00032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 0 screenExample100000Rows00000_00032 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows00032_00064 : List CellEndpoint := [
  ⟨5700894,5895501⟩,
  ⟨5690709,5885331⟩,
  ⟨5680802,5875449⟩,
  ⟨5671159,5865838⟩,
  ⟨5661765,5856484⟩,
  ⟨5652608,5847372⟩,
  ⟨5643675,5838490⟩,
  ⟨5634955,5829827⟩,
  ⟨5626438,5821371⟩,
  ⟨5618115,5813113⟩,
  ⟨5609976,5805043⟩,
  ⟨5602013,5797153⟩,
  ⟨5594220,5789435⟩,
  ⟨5586587,5781880⟩,
  ⟨5579109,5774482⟩,
  ⟨5571780,5767235⟩,
  ⟨5564592,5760132⟩,
  ⟨5557542,5753168⟩,
  ⟨5550623,5746336⟩,
  ⟨5543830,5739632⟩,
  ⟨5537159,5733051⟩,
  ⟨5530605,5726589⟩,
  ⟨5524165,5720240⟩,
  ⟨5517833,5714002⟩,
  ⟨5511608,5707870⟩,
  ⟨5505483,5701840⟩,
  ⟨5499458,5695909⟩,
  ⟨5493527,5690074⟩,
  ⟨5487689,5684332⟩,
  ⟨5481940,5678679⟩,
  ⟨5476277,5673112⟩,
  ⟨5470698,5667630⟩
]

theorem screenExample100000Block00032_00064 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00032 screenExample100000Boundary00064 screenExample100000Rows00032_00064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 32 screenExample100000Rows00032_00064 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows00064_00096 : List CellEndpoint := [
  ⟨5465200,5662229⟩,
  ⟨5459781,5656908⟩,
  ⟨5454439,5651662⟩,
  ⟨5449171,5646492⟩,
  ⟨5443975,5641393⟩,
  ⟨5438850,5636365⟩,
  ⟨5433792,5631404⟩,
  ⟨5428801,5626510⟩,
  ⟨5423875,5621681⟩,
  ⟨5419012,5616914⟩,
  ⟨5414209,5612209⟩,
  ⟨5409467,5607563⟩,
  ⟨5404783,5602975⟩,
  ⟨5400155,5598443⟩,
  ⟨5395583,5593967⟩,
  ⟨5391064,5589544⟩,
  ⟨5386598,5585173⟩,
  ⟨5382184,5580854⟩,
  ⟨5377820,5576585⟩,
  ⟨5373504,5572364⟩,
  ⟨5369237,5568191⟩,
  ⟨5365016,5564065⟩,
  ⟨5360841,5559983⟩,
  ⟨5356711,5555947⟩,
  ⟨5352625,5551953⟩,
  ⟨5348581,5548002⟩,
  ⟨5344579,5544093⟩,
  ⟨5340618,5540224⟩,
  ⟨5336698,5536395⟩,
  ⟨5332816,5532605⟩,
  ⟨5328973,5528853⟩,
  ⟨5325168,5525139⟩
]

theorem screenExample100000Block00064_00096 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00064 screenExample100000Boundary00096 screenExample100000Rows00064_00096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 64 screenExample100000Rows00064_00096 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows00096_00128 : List CellEndpoint := [
  ⟨5321399,5521461⟩,
  ⟨5317667,5517819⟩,
  ⟨5313970,5514212⟩,
  ⟨5310308,5510639⟩,
  ⟨5306680,5507100⟩,
  ⟨5303086,5503595⟩,
  ⟨5299524,5500121⟩,
  ⟨5295994,5496680⟩,
  ⟨5292497,5493270⟩,
  ⟨5289030,5489890⟩,
  ⟨5285593,5486541⟩,
  ⟨5282187,5483221⟩,
  ⟨5278810,5479930⟩,
  ⟨5275461,5476668⟩,
  ⟨5272141,5473433⟩,
  ⟨5268849,5470227⟩,
  ⟨5265584,5467047⟩,
  ⟨5262347,5463893⟩,
  ⟨5259135,5460766⟩,
  ⟨5255950,5457665⟩,
  ⟨5252790,5454588⟩,
  ⟨5249655,5451537⟩,
  ⟨5246545,5448510⟩,
  ⟨5243459,5445506⟩,
  ⟨5240397,5442527⟩,
  ⟨5237359,5439570⟩,
  ⟨5234344,5436637⟩,
  ⟨5231352,5433726⟩,
  ⟨5228382,5430837⟩,
  ⟨5225434,5427969⟩,
  ⟨5222508,5425124⟩,
  ⟨5219603,5422299⟩
]

theorem screenExample100000Block00096_00128 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00096 screenExample100000Boundary00128 screenExample100000Rows00096_00128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 96 screenExample100000Rows00096_00128 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows00128_00160 : List CellEndpoint := [
  ⟨5216720,5419495⟩,
  ⟨5213857,5416712⟩,
  ⟨5211015,5413949⟩,
  ⟨5208193,5411205⟩,
  ⟨5205391,5408481⟩,
  ⟨5202608,5405777⟩,
  ⟨5199845,5403091⟩,
  ⟨5197101,5400424⟩,
  ⟨5194376,5397776⟩,
  ⟨5191669,5395146⟩,
  ⟨5188980,5392534⟩,
  ⟨5186309,5389939⟩,
  ⟨5183656,5387362⟩,
  ⟨5181021,5384802⟩,
  ⟨5178402,5382259⟩,
  ⟨5175801,5379733⟩,
  ⟨5173217,5377223⟩,
  ⟨5170649,5374730⟩,
  ⟨5168097,5372252⟩,
  ⟨5165562,5369791⟩,
  ⟨5163043,5367345⟩,
  ⟨5160539,5364915⟩,
  ⟨5158051,5362499⟩,
  ⟨5155578,5360099⟩,
  ⟨5153120,5357714⟩,
  ⟨5150677,5355343⟩,
  ⟨5148249,5352987⟩,
  ⟨5145835,5350645⟩,
  ⟨5143436,5348317⟩,
  ⟨5141051,5346003⟩,
  ⟨5138680,5343703⟩,
  ⟨5136323,5341416⟩
]

theorem screenExample100000Block00128_00160 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00128 screenExample100000Boundary00160 screenExample100000Rows00128_00160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 128 screenExample100000Rows00128_00160 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows00160_00192 : List CellEndpoint := [
  ⟨5133979,5339143⟩,
  ⟨5131649,5336883⟩,
  ⟨5129333,5334637⟩,
  ⟨5127029,5332403⟩,
  ⟨5124739,5330182⟩,
  ⟨5122461,5327973⟩,
  ⟨5120197,5325777⟩,
  ⟨5117944,5323594⟩,
  ⟨5115705,5321422⟩,
  ⟨5113477,5319263⟩,
  ⟨5111262,5317116⟩,
  ⟨5109059,5314980⟩,
  ⟨5106868,5312856⟩,
  ⟨5104688,5310744⟩,
  ⟨5102520,5308643⟩,
  ⟨5100364,5306553⟩,
  ⟨5098219,5304474⟩,
  ⟨5096085,5302407⟩,
  ⟨5093962,5300350⟩,
  ⟨5091850,5298304⟩,
  ⟨5089750,5296269⟩,
  ⟨5087660,5294244⟩,
  ⟨5085580,5292230⟩,
  ⟨5083511,5290226⟩,
  ⟨5081453,5288232⟩,
  ⟨5079405,5286249⟩,
  ⟨5077367,5284275⟩,
  ⟨5075339,5282311⟩,
  ⟨5073322,5280357⟩,
  ⟨5071314,5278413⟩,
  ⟨5069316,5276478⟩,
  ⟨5067328,5274553⟩
]

theorem screenExample100000Block00160_00192 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00160 screenExample100000Boundary00192 screenExample100000Rows00160_00192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 160 screenExample100000Rows00160_00192 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows00192_00224 : List CellEndpoint := [
  ⟨5065349,5272637⟩,
  ⟨5063380,5270731⟩,
  ⟨5061420,5268834⟩,
  ⟨5059469,5266946⟩,
  ⟨5057528,5265066⟩,
  ⟨5055596,5263196⟩,
  ⟨5053673,5261335⟩,
  ⟨5051759,5259482⟩,
  ⟨5049854,5257639⟩,
  ⟨5047957,5255803⟩,
  ⟨5046069,5253976⟩,
  ⟨5044190,5252158⟩,
  ⟨5042320,5250348⟩,
  ⟨5040458,5248546⟩,
  ⟨5038604,5246753⟩,
  ⟨5036759,5244967⟩,
  ⟨5034921,5243190⟩,
  ⟨5033092,5241421⟩,
  ⟨5031271,5239659⟩,
  ⟨5029458,5237905⟩,
  ⟨5027653,5236159⟩,
  ⟨5025856,5234421⟩,
  ⟨5024067,5232691⟩,
  ⟨5022285,5230967⟩,
  ⟨5020511,5229252⟩,
  ⟨5018744,5227543⟩,
  ⟨5016985,5225842⟩,
  ⟨5015234,5224149⟩,
  ⟨5013490,5222462⟩,
  ⟨5011753,5220783⟩,
  ⟨5010023,5219111⟩,
  ⟨5008301,5217445⟩
]

theorem screenExample100000Block00192_00224 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00192 screenExample100000Boundary00224 screenExample100000Rows00192_00224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 192 screenExample100000Rows00192_00224 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows00224_00256 : List CellEndpoint := [
  ⟨5006586,5215787⟩,
  ⟨5004877,5214136⟩,
  ⟨5003176,5212491⟩,
  ⟨5001482,5210853⟩,
  ⟨4999795,5209222⟩,
  ⟨4998114,5207598⟩,
  ⟨4996440,5205980⟩,
  ⟨4994773,5204369⟩,
  ⟨4993113,5202764⟩,
  ⟨4991459,5201166⟩,
  ⟨4989811,5199574⟩,
  ⟨4988171,5197988⟩,
  ⟨4986536,5196409⟩,
  ⟨4984908,5194836⟩,
  ⟨4983287,5193269⟩,
  ⟨4981671,5191708⟩,
  ⟨4980062,5190154⟩,
  ⟨4978459,5188605⟩,
  ⟨4976862,5187063⟩,
  ⟨4975272,5185526⟩,
  ⟨4973687,5183995⟩,
  ⟨4972108,5182470⟩,
  ⟨4970535,5180951⟩,
  ⟨4968969,5179437⟩,
  ⟨4967407,5177930⟩,
  ⟨4965852,5176427⟩,
  ⟨4964303,5174931⟩,
  ⟨4962759,5173440⟩,
  ⟨4961221,5171955⟩,
  ⟨4959688,5170475⟩,
  ⟨4958162,5169000⟩,
  ⟨4956640,5167531⟩
]

theorem screenExample100000Block00224_00256 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00224 screenExample100000Boundary00256 screenExample100000Rows00224_00256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 224 screenExample100000Rows00224_00256 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows00000_00064 : List CellEndpoint := screenExample100000Rows00000_00032++screenExample100000Rows00032_00064
theorem screenExample100000Block00000_00064 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00000 screenExample100000Boundary00064 screenExample100000Rows00000_00064 :=
  screenExample100000Block00000_00032.append screenExample100000Block00032_00064

def screenExample100000Rows00064_00128 : List CellEndpoint := screenExample100000Rows00064_00096++screenExample100000Rows00096_00128
theorem screenExample100000Block00064_00128 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00064 screenExample100000Boundary00128 screenExample100000Rows00064_00128 :=
  screenExample100000Block00064_00096.append screenExample100000Block00096_00128

def screenExample100000Rows00000_00128 : List CellEndpoint := screenExample100000Rows00000_00064++screenExample100000Rows00064_00128
theorem screenExample100000Block00000_00128 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00000 screenExample100000Boundary00128 screenExample100000Rows00000_00128 :=
  screenExample100000Block00000_00064.append screenExample100000Block00064_00128

def screenExample100000Rows00128_00192 : List CellEndpoint := screenExample100000Rows00128_00160++screenExample100000Rows00160_00192
theorem screenExample100000Block00128_00192 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00128 screenExample100000Boundary00192 screenExample100000Rows00128_00192 :=
  screenExample100000Block00128_00160.append screenExample100000Block00160_00192

def screenExample100000Rows00192_00256 : List CellEndpoint := screenExample100000Rows00192_00224++screenExample100000Rows00224_00256
theorem screenExample100000Block00192_00256 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00192 screenExample100000Boundary00256 screenExample100000Rows00192_00256 :=
  screenExample100000Block00192_00224.append screenExample100000Block00224_00256

def screenExample100000Rows00128_00256 : List CellEndpoint := screenExample100000Rows00128_00192++screenExample100000Rows00192_00256
theorem screenExample100000Block00128_00256 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00128 screenExample100000Boundary00256 screenExample100000Rows00128_00256 :=
  screenExample100000Block00128_00192.append screenExample100000Block00192_00256

def screenExample100000Rows00000_00256 : List CellEndpoint := screenExample100000Rows00000_00128++screenExample100000Rows00128_00256
theorem screenExample100000Block00000_00256 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00000 screenExample100000Boundary00256 screenExample100000Rows00000_00256 :=
  screenExample100000Block00000_00128.append screenExample100000Block00128_00256

end V8.RealModel.ScreenGrid
