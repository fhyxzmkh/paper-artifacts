import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows00256_00288 : List CellEndpoint := [
  ⟨5154200,5357795⟩,
  ⟨5152745,5356385⟩,
  ⟨5151294,5354981⟩,
  ⟨5149849,5353582⟩,
  ⟨5148408,5352188⟩,
  ⟨5146973,5350799⟩,
  ⟨5145543,5349415⟩,
  ⟨5144119,5348036⟩,
  ⟨5142699,5346662⟩,
  ⟨5141284,5345292⟩,
  ⟨5139874,5343928⟩,
  ⟨5138469,5342568⟩,
  ⟨5137068,5341213⟩,
  ⟨5135673,5339863⟩,
  ⟨5134283,5338517⟩,
  ⟨5132897,5337176⟩,
  ⟨5131516,5335840⟩,
  ⟨5130139,5334508⟩,
  ⟨5128768,5333181⟩,
  ⟨5127401,5331858⟩,
  ⟨5126038,5330540⟩,
  ⟨5124681,5329226⟩,
  ⟨5123327,5327917⟩,
  ⟨5121978,5326612⟩,
  ⟨5120634,5325312⟩,
  ⟨5119294,5324016⟩,
  ⟨5117959,5322724⟩,
  ⟨5116628,5321436⟩,
  ⟨5115301,5320153⟩,
  ⟨5113979,5318874⟩,
  ⟨5112661,5317599⟩,
  ⟨5111347,5316328⟩
]

theorem screenA268900Block00256_00288 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00256 screenA268900Boundary00288 screenA268900Rows00256_00288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 256 screenA268900Rows00256_00288 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows00288_00320 : List CellEndpoint := [
  ⟨5110037,5315062⟩,
  ⟨5108732,5313799⟩,
  ⟨5107431,5312541⟩,
  ⟨5106134,5311287⟩,
  ⟨5104841,5310036⟩,
  ⟨5103552,5308790⟩,
  ⟨5102267,5307548⟩,
  ⟨5100987,5306309⟩,
  ⟨5099710,5305075⟩,
  ⟨5098437,5303844⟩,
  ⟨5097169,5302618⟩,
  ⟨5095904,5301395⟩,
  ⟨5094643,5300176⟩,
  ⟨5093386,5298960⟩,
  ⟨5092133,5297749⟩,
  ⟨5090884,5296541⟩,
  ⟨5089638,5295337⟩,
  ⟨5088397,5294137⟩,
  ⟨5087159,5292940⟩,
  ⟨5085925,5291747⟩,
  ⟨5084694,5290558⟩,
  ⟨5083468,5289372⟩,
  ⟨5082245,5288190⟩,
  ⟨5081025,5287011⟩,
  ⟨5079810,5285836⟩,
  ⟨5078597,5284665⟩,
  ⟨5077389,5283497⟩,
  ⟨5076184,5282332⟩,
  ⟨5074982,5281171⟩,
  ⟨5073785,5280013⟩,
  ⟨5072590,5278859⟩,
  ⟨5071399,5277708⟩
]

theorem screenA268900Block00288_00320 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00288 screenA268900Boundary00320 screenA268900Rows00288_00320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 288 screenA268900Rows00288_00320 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows00320_00352 : List CellEndpoint := [
  ⟨5070212,5276561⟩,
  ⟨5069028,5275416⟩,
  ⟨5067847,5274276⟩,
  ⟨5066670,5273138⟩,
  ⟨5065496,5272004⟩,
  ⟨5064325,5270873⟩,
  ⟨5063158,5269745⟩,
  ⟨5061994,5268620⟩,
  ⟨5060834,5267499⟩,
  ⟨5059677,5266381⟩,
  ⟨5058522,5265266⟩,
  ⟨5057372,5264154⟩,
  ⟨5056224,5263046⟩,
  ⟨5055080,5261940⟩,
  ⟨5053938,5260838⟩,
  ⟨5052800,5259738⟩,
  ⟨5051666,5258642⟩,
  ⟨5050534,5257549⟩,
  ⟨5049405,5256458⟩,
  ⟨5048279,5255371⟩,
  ⟨5047157,5254287⟩,
  ⟨5046038,5253206⟩,
  ⟨5044921,5252127⟩,
  ⟨5043808,5251052⟩,
  ⟨5042697,5249980⟩,
  ⟨5041590,5248910⟩,
  ⟨5040485,5247843⟩,
  ⟨5039384,5246780⟩,
  ⟨5038285,5245719⟩,
  ⟨5037190,5244661⟩,
  ⟨5036097,5243605⟩,
  ⟨5035007,5242553⟩
]

theorem screenA268900Block00320_00352 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00320 screenA268900Boundary00352 screenA268900Rows00320_00352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 320 screenA268900Rows00320_00352 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows00352_00384 : List CellEndpoint := [
  ⟨5033920,5241503⟩,
  ⟨5032836,5240457⟩,
  ⟨5031755,5239413⟩,
  ⟨5030677,5238371⟩,
  ⟨5029601,5237333⟩,
  ⟨5028528,5236297⟩,
  ⟨5027458,5235264⟩,
  ⟨5026391,5234233⟩,
  ⟨5025326,5233205⟩,
  ⟨5024264,5232180⟩,
  ⟨5023205,5231158⟩,
  ⟨5022149,5230138⟩,
  ⟨5021095,5229121⟩,
  ⟨5020044,5228106⟩,
  ⟨5018996,5227094⟩,
  ⟨5017950,5226085⟩,
  ⟨5016907,5225078⟩,
  ⟨5015867,5224073⟩,
  ⟨5014829,5223072⟩,
  ⟨5013794,5222072⟩,
  ⟨5012761,5221076⟩,
  ⟨5011731,5220081⟩,
  ⟨5010703,5219090⟩,
  ⟨5009678,5218100⟩,
  ⟨5008656,5217113⟩,
  ⟨5007636,5216129⟩,
  ⟨5006619,5215147⟩,
  ⟨5005604,5214167⟩,
  ⟨5004591,5213190⟩,
  ⟨5003581,5212216⟩,
  ⟨5002574,5211243⟩,
  ⟨5001568,5210273⟩
]

theorem screenA268900Block00352_00384 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00352 screenA268900Boundary00384 screenA268900Rows00352_00384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 352 screenA268900Rows00352_00384 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows00384_00416 : List CellEndpoint := [
  ⟨5000566,5209306⟩,
  ⟨4999565,5208340⟩,
  ⟨4998568,5207377⟩,
  ⟨4997572,5206417⟩,
  ⟨4996579,5205459⟩,
  ⟨4995588,5204503⟩,
  ⟨4994600,5203549⟩,
  ⟨4993614,5202597⟩,
  ⟨4992630,5201648⟩,
  ⟨4991649,5200701⟩,
  ⟨4990669,5199757⟩,
  ⟨4989693,5198814⟩,
  ⟨4988718,5197874⟩,
  ⟨4987746,5196936⟩,
  ⟨4986776,5196000⟩,
  ⟨4985808,5195067⟩,
  ⟨4984843,5194135⟩,
  ⟨4983879,5193206⟩,
  ⟨4982918,5192279⟩,
  ⟨4981960,5191354⟩,
  ⟨4981003,5190431⟩,
  ⟨4980049,5189511⟩,
  ⟨4979096,5188592⟩,
  ⟨4978146,5187676⟩,
  ⟨4977198,5186761⟩,
  ⟨4976253,5185849⟩,
  ⟨4975309,5184939⟩,
  ⟨4974367,5184031⟩,
  ⟨4973428,5183125⟩,
  ⟨4972491,5182221⟩,
  ⟨4971555,5181319⟩,
  ⟨4970622,5180419⟩
]

theorem screenA268900Block00384_00416 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00384 screenA268900Boundary00416 screenA268900Rows00384_00416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 384 screenA268900Rows00384_00416 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows00416_00448 : List CellEndpoint := [
  ⟨4969691,5179521⟩,
  ⟨4968762,5178625⟩,
  ⟨4967835,5177731⟩,
  ⟨4966911,5176839⟩,
  ⟨4965988,5175949⟩,
  ⟨4965067,5175061⟩,
  ⟨4964148,5174175⟩,
  ⟨4963232,5173291⟩,
  ⟨4962317,5172409⟩,
  ⟨4961404,5171529⟩,
  ⟨4960493,5170651⟩,
  ⟨4959584,5169775⟩,
  ⟨4958678,5168900⟩,
  ⟨4957773,5168028⟩,
  ⟨4956870,5167157⟩,
  ⟨4955969,5166288⟩,
  ⟨4955070,5165422⟩,
  ⟨4954173,5164557⟩,
  ⟨4953277,5163694⟩,
  ⟨4952384,5162832⟩,
  ⟨4951493,5161973⟩,
  ⟨4950603,5161115⟩,
  ⟨4949716,5160260⟩,
  ⟨4948830,5159406⟩,
  ⟨4947946,5158554⟩,
  ⟨4947064,5157703⟩,
  ⟨4946184,5156855⟩,
  ⟨4945305,5156008⟩,
  ⟨4944429,5155163⟩,
  ⟨4943554,5154320⟩,
  ⟨4942681,5153479⟩,
  ⟨4941810,5152639⟩
]

theorem screenA268900Block00416_00448 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00416 screenA268900Boundary00448 screenA268900Rows00416_00448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 416 screenA268900Rows00416_00448 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows00448_00480 : List CellEndpoint := [
  ⟨4940941,5151801⟩,
  ⟨4940073,5150965⟩,
  ⟨4939207,5150130⟩,
  ⟨4938343,5149298⟩,
  ⟨4937481,5148467⟩,
  ⟨4936621,5147637⟩,
  ⟨4935762,5146810⟩,
  ⟨4934905,5145984⟩,
  ⟨4934050,5145160⟩,
  ⟨4933197,5144337⟩,
  ⟨4932345,5143516⟩,
  ⟨4931495,5142697⟩,
  ⟨4930647,5141880⟩,
  ⟨4929800,5141064⟩,
  ⟨4928955,5140250⟩,
  ⟨4928112,5139437⟩,
  ⟨4927271,5138626⟩,
  ⟨4926431,5137817⟩,
  ⟨4925593,5137009⟩,
  ⟨4924756,5136203⟩,
  ⟨4923921,5135399⟩,
  ⟨4923088,5134596⟩,
  ⟨4922256,5133795⟩,
  ⟨4921426,5132995⟩,
  ⟨4920598,5132197⟩,
  ⟨4919771,5131400⟩,
  ⟨4918946,5130605⟩,
  ⟨4918123,5129812⟩,
  ⟨4917301,5129020⟩,
  ⟨4916481,5128230⟩,
  ⟨4915662,5127441⟩,
  ⟨4914845,5126654⟩
]

theorem screenA268900Block00448_00480 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00448 screenA268900Boundary00480 screenA268900Rows00448_00480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 448 screenA268900Rows00448_00480 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows00480_00512 : List CellEndpoint := [
  ⟨4914029,5125868⟩,
  ⟨4913215,5125084⟩,
  ⟨4912403,5124301⟩,
  ⟨4911592,5123520⟩,
  ⟨4910783,5122741⟩,
  ⟨4909975,5121962⟩,
  ⟨4909169,5121186⟩,
  ⟨4908364,5120411⟩,
  ⟨4907561,5119637⟩,
  ⟨4906759,5118865⟩,
  ⟨4905959,5118094⟩,
  ⟨4905161,5117325⟩,
  ⟨4904363,5116557⟩,
  ⟨4903568,5115791⟩,
  ⟨4902774,5115026⟩,
  ⟨4901981,5114262⟩,
  ⟨4901190,5113500⟩,
  ⟨4900400,5112740⟩,
  ⟨4899612,5111980⟩,
  ⟨4898825,5111223⟩,
  ⟨4898040,5110466⟩,
  ⟨4897256,5109711⟩,
  ⟨4896473,5108958⟩,
  ⟨4895692,5108206⟩,
  ⟨4894913,5107455⟩,
  ⟨4894135,5106705⟩,
  ⟨4893358,5105957⟩,
  ⟨4892583,5105211⟩,
  ⟨4891809,5104466⟩,
  ⟨4891036,5103722⟩,
  ⟨4890265,5102979⟩,
  ⟨4889496,5102238⟩
]

theorem screenA268900Block00480_00512 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00480 screenA268900Boundary00512 screenA268900Rows00480_00512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 480 screenA268900Rows00480_00512 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows00256_00320 : List CellEndpoint := screenA268900Rows00256_00288++screenA268900Rows00288_00320
theorem screenA268900Block00256_00320 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00256 screenA268900Boundary00320 screenA268900Rows00256_00320 :=
  screenA268900Block00256_00288.append screenA268900Block00288_00320

def screenA268900Rows00320_00384 : List CellEndpoint := screenA268900Rows00320_00352++screenA268900Rows00352_00384
theorem screenA268900Block00320_00384 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00320 screenA268900Boundary00384 screenA268900Rows00320_00384 :=
  screenA268900Block00320_00352.append screenA268900Block00352_00384

def screenA268900Rows00256_00384 : List CellEndpoint := screenA268900Rows00256_00320++screenA268900Rows00320_00384
theorem screenA268900Block00256_00384 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00256 screenA268900Boundary00384 screenA268900Rows00256_00384 :=
  screenA268900Block00256_00320.append screenA268900Block00320_00384

def screenA268900Rows00384_00448 : List CellEndpoint := screenA268900Rows00384_00416++screenA268900Rows00416_00448
theorem screenA268900Block00384_00448 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00384 screenA268900Boundary00448 screenA268900Rows00384_00448 :=
  screenA268900Block00384_00416.append screenA268900Block00416_00448

def screenA268900Rows00448_00512 : List CellEndpoint := screenA268900Rows00448_00480++screenA268900Rows00480_00512
theorem screenA268900Block00448_00512 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00448 screenA268900Boundary00512 screenA268900Rows00448_00512 :=
  screenA268900Block00448_00480.append screenA268900Block00480_00512

def screenA268900Rows00384_00512 : List CellEndpoint := screenA268900Rows00384_00448++screenA268900Rows00448_00512
theorem screenA268900Block00384_00512 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00384 screenA268900Boundary00512 screenA268900Rows00384_00512 :=
  screenA268900Block00384_00448.append screenA268900Block00448_00512

def screenA268900Rows00256_00512 : List CellEndpoint := screenA268900Rows00256_00384++screenA268900Rows00384_00512
theorem screenA268900Block00256_00512 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00256 screenA268900Boundary00512 screenA268900Rows00256_00512 :=
  screenA268900Block00256_00384.append screenA268900Block00384_00512

end V8.RealModel.ScreenGrid
