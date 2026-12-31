import V8Math.ScreenA606900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA606900Rows00512_00544 : List CellEndpoint := [
  ⟨5055693,5262146⟩,
  ⟨5054950,5261428⟩,
  ⟨5054208,5260712⟩,
  ⟨5053467,5259997⟩,
  ⟨5052728,5259284⟩,
  ⟨5051990,5258572⟩,
  ⟨5051253,5257861⟩,
  ⟨5050518,5257151⟩,
  ⟨5049784,5256443⟩,
  ⟨5049051,5255736⟩,
  ⟨5048320,5255030⟩,
  ⟨5047590,5254326⟩,
  ⟨5046861,5253622⟩,
  ⟨5046133,5252920⟩,
  ⟨5045407,5252220⟩,
  ⟨5044682,5251520⟩,
  ⟨5043959,5250822⟩,
  ⟨5043236,5250125⟩,
  ⟨5042515,5249429⟩,
  ⟨5041795,5248735⟩,
  ⟨5041077,5248041⟩,
  ⟨5040359,5247349⟩,
  ⟨5039643,5246658⟩,
  ⟨5038928,5245968⟩,
  ⟨5038215,5245280⟩,
  ⟨5037502,5244593⟩,
  ⟨5036791,5243906⟩,
  ⟨5036081,5243221⟩,
  ⟨5035372,5242538⟩,
  ⟨5034665,5241855⟩,
  ⟨5033959,5241174⟩,
  ⟨5033254,5240494⟩
]

theorem screenA606900Block00512_00544 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00512 screenA606900Boundary00544 screenA606900Rows00512_00544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 512 screenA606900Rows00512_00544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows00544_00576 : List CellEndpoint := [
  ⟨5032550,5239814⟩,
  ⟨5031847,5239137⟩,
  ⟨5031146,5238460⟩,
  ⟨5030445,5237784⟩,
  ⟨5029746,5237110⟩,
  ⟨5029048,5236437⟩,
  ⟨5028351,5235764⟩,
  ⟨5027656,5235093⟩,
  ⟨5026961,5234424⟩,
  ⟨5026268,5233755⟩,
  ⟨5025576,5233087⟩,
  ⟨5024885,5232421⟩,
  ⟨5024195,5231756⟩,
  ⟨5023507,5231091⟩,
  ⟨5022819,5230428⟩,
  ⟨5022133,5229766⟩,
  ⟨5021448,5229105⟩,
  ⟨5020764,5228445⟩,
  ⟨5020081,5227787⟩,
  ⟨5019399,5227129⟩,
  ⟨5018718,5226473⟩,
  ⟨5018039,5225817⟩,
  ⟨5017360,5225163⟩,
  ⟨5016683,5224510⟩,
  ⟨5016007,5223857⟩,
  ⟨5015331,5223206⟩,
  ⟨5014657,5222556⟩,
  ⟨5013984,5221907⟩,
  ⟨5013313,5221259⟩,
  ⟨5012642,5220612⟩,
  ⟨5011972,5219967⟩,
  ⟨5011304,5219322⟩
]

theorem screenA606900Block00544_00576 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00544 screenA606900Boundary00576 screenA606900Rows00544_00576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 544 screenA606900Rows00544_00576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows00576_00608 : List CellEndpoint := [
  ⟨5010636,5218678⟩,
  ⟨5009970,5218035⟩,
  ⟨5009304,5217394⟩,
  ⟨5008640,5216753⟩,
  ⟨5007977,5216114⟩,
  ⟨5007314,5215475⟩,
  ⟨5006653,5214837⟩,
  ⟨5005993,5214201⟩,
  ⟨5005334,5213565⟩,
  ⟨5004676,5212931⟩,
  ⟨5004019,5212298⟩,
  ⟨5003363,5211665⟩,
  ⟨5002708,5211034⟩,
  ⟨5002055,5210403⟩,
  ⟨5001402,5209774⟩,
  ⟨5000750,5209145⟩,
  ⟨5000099,5208518⟩,
  ⟨4999449,5207891⟩,
  ⟨4998801,5207266⟩,
  ⟨4998153,5206641⟩,
  ⟨4997506,5206018⟩,
  ⟨4996860,5205395⟩,
  ⟨4996216,5204774⟩,
  ⟨4995572,5204153⟩,
  ⟨4994929,5203533⟩,
  ⟨4994288,5202915⟩,
  ⟨4993647,5202297⟩,
  ⟨4993007,5201680⟩,
  ⟨4992368,5201064⟩,
  ⟨4991730,5200450⟩,
  ⟨4991094,5199836⟩,
  ⟨4990458,5199223⟩
]

theorem screenA606900Block00576_00608 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00576 screenA606900Boundary00608 screenA606900Rows00576_00608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 576 screenA606900Rows00576_00608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows00608_00640 : List CellEndpoint := [
  ⟨4989823,5198611⟩,
  ⟨4989189,5198000⟩,
  ⟨4988556,5197389⟩,
  ⟨4987924,5196780⟩,
  ⟨4987293,5196172⟩,
  ⟨4986663,5195564⟩,
  ⟨4986034,5194958⟩,
  ⟨4985406,5194353⟩,
  ⟨4984778,5193748⟩,
  ⟨4984152,5193144⟩,
  ⟨4983527,5192541⟩,
  ⟨4982902,5191940⟩,
  ⟨4982279,5191339⟩,
  ⟨4981656,5190739⟩,
  ⟨4981035,5190139⟩,
  ⟨4980414,5189541⟩,
  ⟨4979794,5188944⟩,
  ⟨4979175,5188347⟩,
  ⟨4978557,5187752⟩,
  ⟨4977940,5187157⟩,
  ⟨4977324,5186563⟩,
  ⟨4976709,5185970⟩,
  ⟨4976095,5185378⟩,
  ⟨4975481,5184787⟩,
  ⟨4974869,5184197⟩,
  ⟨4974257,5183607⟩,
  ⟨4973646,5183019⟩,
  ⟨4973037,5182431⟩,
  ⟨4972428,5181844⟩,
  ⟨4971820,5181258⟩,
  ⟨4971213,5180673⟩,
  ⟨4970606,5180089⟩
]

theorem screenA606900Block00608_00640 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00608 screenA606900Boundary00640 screenA606900Rows00608_00640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 608 screenA606900Rows00608_00640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows00640_00672 : List CellEndpoint := [
  ⟨4970001,5179505⟩,
  ⟨4969396,5178923⟩,
  ⟨4968793,5178341⟩,
  ⟨4968190,5177760⟩,
  ⟨4967588,5177180⟩,
  ⟨4966987,5176601⟩,
  ⟨4966387,5176023⟩,
  ⟨4965787,5175445⟩,
  ⟨4965189,5174868⟩,
  ⟨4964591,5174293⟩,
  ⟨4963994,5173718⟩,
  ⟨4963399,5173143⟩,
  ⟨4962803,5172570⟩,
  ⟨4962209,5171997⟩,
  ⟨4961616,5171426⟩,
  ⟨4961023,5170855⟩,
  ⟨4960432,5170285⟩,
  ⟨4959841,5169715⟩,
  ⟨4959251,5169147⟩,
  ⟨4958661,5168579⟩,
  ⟨4958073,5168012⟩,
  ⟨4957485,5167446⟩,
  ⟨4956899,5166881⟩,
  ⟨4956313,5166316⟩,
  ⟨4955728,5165753⟩,
  ⟨4955143,5165190⟩,
  ⟨4954560,5164628⟩,
  ⟨4953977,5164066⟩,
  ⟨4953395,5163506⟩,
  ⟨4952814,5162946⟩,
  ⟨4952234,5162387⟩,
  ⟨4951655,5161829⟩
]

theorem screenA606900Block00640_00672 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00640 screenA606900Boundary00672 screenA606900Rows00640_00672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 640 screenA606900Rows00640_00672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows00672_00704 : List CellEndpoint := [
  ⟨4951076,5161271⟩,
  ⟨4950498,5160714⟩,
  ⟨4949921,5160159⟩,
  ⟨4949345,5159603⟩,
  ⟨4948769,5159049⟩,
  ⟨4948195,5158495⟩,
  ⟨4947621,5157943⟩,
  ⟨4947048,5157390⟩,
  ⟨4946475,5156839⟩,
  ⟨4945904,5156289⟩,
  ⟨4945333,5155739⟩,
  ⟨4944763,5155190⟩,
  ⟨4944194,5154641⟩,
  ⟨4943625,5154094⟩,
  ⟨4943057,5153547⟩,
  ⟨4942490,5153001⟩,
  ⟨4941924,5152456⟩,
  ⟨4941359,5151911⟩,
  ⟨4940794,5151367⟩,
  ⟨4940230,5150824⟩,
  ⟨4939667,5150281⟩,
  ⟨4939105,5149740⟩,
  ⟨4938543,5149199⟩,
  ⟨4937982,5148659⟩,
  ⟨4937422,5148119⟩,
  ⟨4936863,5147580⟩,
  ⟨4936304,5147042⟩,
  ⟨4935746,5146505⟩,
  ⟨4935189,5145968⟩,
  ⟨4934632,5145432⟩,
  ⟨4934077,5144897⟩,
  ⟨4933522,5144363⟩
]

theorem screenA606900Block00672_00704 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00672 screenA606900Boundary00704 screenA606900Rows00672_00704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 672 screenA606900Rows00672_00704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows00704_00736 : List CellEndpoint := [
  ⟨4932967,5143829⟩,
  ⟨4932414,5143296⟩,
  ⟨4931861,5142763⟩,
  ⟨4931309,5142232⟩,
  ⟨4930758,5141701⟩,
  ⟨4930207,5141171⟩,
  ⟨4929657,5140641⟩,
  ⟨4929108,5140112⟩,
  ⟨4928559,5139584⟩,
  ⟨4928012,5139056⟩,
  ⟨4927464,5138530⟩,
  ⟨4926918,5138003⟩,
  ⟨4926372,5137478⟩,
  ⟨4925828,5136953⟩,
  ⟨4925283,5136429⟩,
  ⟨4924740,5135906⟩,
  ⟨4924197,5135383⟩,
  ⟨4923655,5134861⟩,
  ⟨4923113,5134340⟩,
  ⟨4922572,5133819⟩,
  ⟨4922032,5133299⟩,
  ⟨4921493,5132780⟩,
  ⟨4920954,5132261⟩,
  ⟨4920416,5131743⟩,
  ⟨4919879,5131226⟩,
  ⟨4919342,5130709⟩,
  ⟨4918806,5130193⟩,
  ⟨4918271,5129677⟩,
  ⟨4917736,5129163⟩,
  ⟨4917203,5128649⟩,
  ⟨4916669,5128135⟩,
  ⟨4916137,5127622⟩
]

theorem screenA606900Block00704_00736 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00704 screenA606900Boundary00736 screenA606900Rows00704_00736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 704 screenA606900Rows00704_00736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows00736_00768 : List CellEndpoint := [
  ⟨4915605,5127110⟩,
  ⟨4915074,5126599⟩,
  ⟨4914543,5126088⟩,
  ⟨4914013,5125578⟩,
  ⟨4913484,5125068⟩,
  ⟨4912955,5124559⟩,
  ⟨4912427,5124051⟩,
  ⟨4911900,5123544⟩,
  ⟨4911373,5123037⟩,
  ⟨4910847,5122530⟩,
  ⟨4910322,5122024⟩,
  ⟨4909797,5121519⟩,
  ⟨4909273,5121015⟩,
  ⟨4908750,5120511⟩,
  ⟨4908227,5120008⟩,
  ⟨4907705,5119505⟩,
  ⟨4907184,5119003⟩,
  ⟨4906663,5118502⟩,
  ⟨4906143,5118001⟩,
  ⟨4905623,5117501⟩,
  ⟨4905104,5117002⟩,
  ⟨4904586,5116503⟩,
  ⟨4904068,5116005⟩,
  ⟨4903551,5115507⟩,
  ⟨4903035,5115010⟩,
  ⟨4902519,5114514⟩,
  ⟨4902004,5114018⟩,
  ⟨4901490,5113522⟩,
  ⟨4900976,5113028⟩,
  ⟨4900463,5112534⟩,
  ⟨4899950,5112040⟩,
  ⟨4899438,5111548⟩
]

theorem screenA606900Block00736_00768 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00736 screenA606900Boundary00768 screenA606900Rows00736_00768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 736 screenA606900Rows00736_00768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows00768_00800 : List CellEndpoint := [
  ⟨4898927,5111055⟩,
  ⟨4898416,5110564⟩,
  ⟨4897906,5110073⟩,
  ⟨4897396,5109582⟩,
  ⟨4896887,5109093⟩,
  ⟨4896379,5108603⟩,
  ⟨4895871,5108115⟩,
  ⟨4895364,5107627⟩,
  ⟨4894858,5107139⟩,
  ⟨4894352,5106652⟩,
  ⟨4893846,5106166⟩,
  ⟨4893342,5105680⟩,
  ⟨4892837,5105195⟩,
  ⟨4892334,5104710⟩,
  ⟨4891831,5104226⟩,
  ⟨4891329,5103743⟩,
  ⟨4890827,5103260⟩,
  ⟨4890326,5102778⟩,
  ⟨4889825,5102296⟩,
  ⟨4889325,5101815⟩,
  ⟨4888826,5101335⟩,
  ⟨4888327,5100855⟩,
  ⟨4887829,5100375⟩,
  ⟨4887331,5099896⟩,
  ⟨4886834,5099418⟩,
  ⟨4886338,5098940⟩,
  ⟨4885842,5098463⟩,
  ⟨4885347,5097986⟩,
  ⟨4884852,5097510⟩,
  ⟨4884358,5097035⟩,
  ⟨4883864,5096560⟩,
  ⟨4883371,5096085⟩
]

theorem screenA606900Block00768_00800 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00768 screenA606900Boundary00800 screenA606900Rows00768_00800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 768 screenA606900Rows00768_00800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows00800_00832 : List CellEndpoint := [
  ⟨4882879,5095612⟩,
  ⟨4882387,5095138⟩,
  ⟨4881896,5094666⟩,
  ⟨4881405,5094193⟩,
  ⟨4880915,5093722⟩,
  ⟨4880425,5093251⟩,
  ⟨4879936,5092780⟩,
  ⟨4879447,5092310⟩,
  ⟨4878960,5091841⟩,
  ⟨4878472,5091372⟩,
  ⟨4877985,5090903⟩,
  ⟨4877499,5090435⟩,
  ⟨4877013,5089968⟩,
  ⟨4876528,5089501⟩,
  ⟨4876044,5089035⟩,
  ⟨4875559,5088569⟩,
  ⟨4875076,5088104⟩,
  ⟨4874593,5087639⟩,
  ⟨4874111,5087175⟩,
  ⟨4873629,5086712⟩,
  ⟨4873147,5086249⟩,
  ⟨4872667,5085786⟩,
  ⟨4872186,5085324⟩,
  ⟨4871707,5084863⟩,
  ⟨4871227,5084402⟩,
  ⟨4870749,5083941⟩,
  ⟨4870271,5083481⟩,
  ⟨4869793,5083022⟩,
  ⟨4869316,5082563⟩,
  ⟨4868840,5082104⟩,
  ⟨4868364,5081646⟩,
  ⟨4867888,5081189⟩
]

theorem screenA606900Block00800_00832 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00800 screenA606900Boundary00832 screenA606900Rows00800_00832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 800 screenA606900Rows00800_00832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows00832_00864 : List CellEndpoint := [
  ⟨4867413,5080732⟩,
  ⟨4866939,5080276⟩,
  ⟨4866465,5079820⟩,
  ⟨4865992,5079365⟩,
  ⟨4865519,5078910⟩,
  ⟨4865047,5078456⟩,
  ⟨4864575,5078002⟩,
  ⟨4864104,5077548⟩,
  ⟨4863633,5077096⟩,
  ⟨4863163,5076643⟩,
  ⟨4862693,5076192⟩,
  ⟨4862224,5075740⟩,
  ⟨4861755,5075289⟩,
  ⟨4861287,5074839⟩,
  ⟨4860819,5074389⟩,
  ⟨4860352,5073940⟩,
  ⟨4859885,5073491⟩,
  ⟨4859419,5073043⟩,
  ⟨4858954,5072595⟩,
  ⟨4858489,5072148⟩,
  ⟨4858024,5071701⟩,
  ⟨4857560,5071254⟩,
  ⟨4857096,5070808⟩,
  ⟨4856633,5070363⟩,
  ⟨4856171,5069918⟩,
  ⟨4855708,5069474⟩,
  ⟨4855247,5069030⟩,
  ⟨4854786,5068586⟩,
  ⟨4854325,5068143⟩,
  ⟨4853865,5067701⟩,
  ⟨4853405,5067259⟩,
  ⟨4852946,5066817⟩
]

theorem screenA606900Block00832_00864 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00832 screenA606900Boundary00864 screenA606900Rows00832_00864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 832 screenA606900Rows00832_00864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows00864_00896 : List CellEndpoint := [
  ⟨4852488,5066376⟩,
  ⟨4852029,5065935⟩,
  ⟨4851572,5065495⟩,
  ⟨4851115,5065056⟩,
  ⟨4850658,5064616⟩,
  ⟨4850202,5064178⟩,
  ⟨4849746,5063739⟩,
  ⟨4849291,5063302⟩,
  ⟨4848836,5062864⟩,
  ⟨4848382,5062427⟩,
  ⟨4847928,5061991⟩,
  ⟨4847475,5061555⟩,
  ⟨4847022,5061120⟩,
  ⟨4846569,5060685⟩,
  ⟨4846117,5060250⟩,
  ⟨4845666,5059816⟩,
  ⟨4845215,5059382⟩,
  ⟨4844765,5058949⟩,
  ⟨4844315,5058516⟩,
  ⟨4843865,5058084⟩,
  ⟨4843416,5057652⟩,
  ⟨4842968,5057221⟩,
  ⟨4842519,5056790⟩,
  ⟨4842072,5056360⟩,
  ⟨4841625,5055930⟩,
  ⟨4841178,5055500⟩,
  ⟨4840732,5055071⟩,
  ⟨4840286,5054642⟩,
  ⟨4839840,5054214⟩,
  ⟨4839396,5053786⟩,
  ⟨4838951,5053359⟩,
  ⟨4838507,5052932⟩
]

theorem screenA606900Block00864_00896 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00864 screenA606900Boundary00896 screenA606900Rows00864_00896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 864 screenA606900Rows00864_00896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows00896_00928 : List CellEndpoint := [
  ⟨4838064,5052506⟩,
  ⟨4837621,5052080⟩,
  ⟨4837178,5051654⟩,
  ⟨4836736,5051229⟩,
  ⟨4836294,5050805⟩,
  ⟨4835853,5050380⟩,
  ⟨4835412,5049957⟩,
  ⟨4834972,5049533⟩,
  ⟨4834532,5049110⟩,
  ⟨4834093,5048688⟩,
  ⟨4833654,5048266⟩,
  ⟨4833215,5047844⟩,
  ⟨4832777,5047423⟩,
  ⟨4832339,5047002⟩,
  ⟨4831902,5046582⟩,
  ⟨4831465,5046162⟩,
  ⟨4831029,5045743⟩,
  ⟨4830593,5045324⟩,
  ⟨4830158,5044905⟩,
  ⟨4829723,5044487⟩,
  ⟨4829288,5044069⟩,
  ⟨4828854,5043652⟩,
  ⟨4828420,5043235⟩,
  ⟨4827987,5042818⟩,
  ⟨4827554,5042402⟩,
  ⟨4827122,5041987⟩,
  ⟨4826690,5041571⟩,
  ⟨4826259,5041157⟩,
  ⟨4825828,5040742⟩,
  ⟨4825397,5040328⟩,
  ⟨4824967,5039915⟩,
  ⟨4824537,5039501⟩
]

theorem screenA606900Block00896_00928 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00896 screenA606900Boundary00928 screenA606900Rows00896_00928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 896 screenA606900Rows00896_00928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows00928_00960 : List CellEndpoint := [
  ⟨4824108,5039089⟩,
  ⟨4823679,5038676⟩,
  ⟨4823250,5038264⟩,
  ⟨4822822,5037853⟩,
  ⟨4822394,5037442⟩,
  ⟨4821967,5037031⟩,
  ⟨4821540,5036621⟩,
  ⟨4821114,5036211⟩,
  ⟨4820688,5035802⟩,
  ⟨4820262,5035393⟩,
  ⟨4819837,5034984⟩,
  ⟨4819412,5034576⟩,
  ⟨4818988,5034168⟩,
  ⟨4818564,5033760⟩,
  ⟨4818141,5033353⟩,
  ⟨4817718,5032947⟩,
  ⟨4817295,5032541⟩,
  ⟨4816873,5032135⟩,
  ⟨4816451,5031729⟩,
  ⟨4816030,5031324⟩,
  ⟨4815609,5030920⟩,
  ⟨4815188,5030515⟩,
  ⟨4814768,5030112⟩,
  ⟨4814348,5029708⟩,
  ⟨4813929,5029305⟩,
  ⟨4813510,5028902⟩,
  ⟨4813091,5028500⟩,
  ⟨4812673,5028098⟩,
  ⟨4812255,5027697⟩,
  ⟨4811838,5027296⟩,
  ⟨4811421,5026895⟩,
  ⟨4811004,5026495⟩
]

theorem screenA606900Block00928_00960 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00928 screenA606900Boundary00960 screenA606900Rows00928_00960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 928 screenA606900Rows00928_00960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows00960_00992 : List CellEndpoint := [
  ⟨4810588,5026095⟩,
  ⟨4810173,5025695⟩,
  ⟨4809757,5025296⟩,
  ⟨4809342,5024897⟩,
  ⟨4808928,5024499⟩,
  ⟨4808514,5024101⟩,
  ⟨4808100,5023703⟩,
  ⟨4807686,5023306⟩,
  ⟨4807273,5022909⟩,
  ⟨4806861,5022513⟩,
  ⟨4806449,5022117⟩,
  ⟨4806037,5021721⟩,
  ⟨4805626,5021325⟩,
  ⟨4805215,5020931⟩,
  ⟨4804804,5020536⟩,
  ⟨4804394,5020142⟩,
  ⟨4803984,5019748⟩,
  ⟨4803574,5019354⟩,
  ⟨4803165,5018961⟩,
  ⟨4802757,5018569⟩,
  ⟨4802348,5018176⟩,
  ⟨4801940,5017784⟩,
  ⟨4801533,5017393⟩,
  ⟨4801126,5017001⟩,
  ⟨4800719,5016611⟩,
  ⟨4800313,5016220⟩,
  ⟨4799906,5015830⟩,
  ⟨4799501,5015440⟩,
  ⟨4799096,5015051⟩,
  ⟨4798691,5014662⟩,
  ⟨4798286,5014273⟩,
  ⟨4797882,5013885⟩
]

theorem screenA606900Block00960_00992 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00960 screenA606900Boundary00992 screenA606900Rows00960_00992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 960 screenA606900Rows00960_00992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows00992_01024 : List CellEndpoint := [
  ⟨4797478,5013497⟩,
  ⟨4797075,5013109⟩,
  ⟨4796672,5012722⟩,
  ⟨4796269,5012335⟩,
  ⟨4795867,5011949⟩,
  ⟨4795465,5011563⟩,
  ⟨4795064,5011177⟩,
  ⟨4794663,5010792⟩,
  ⟨4794262,5010406⟩,
  ⟨4793861,5010022⟩,
  ⟨4793461,5009637⟩,
  ⟨4793062,5009253⟩,
  ⟨4792662,5008870⟩,
  ⟨4792264,5008487⟩,
  ⟨4791865,5008104⟩,
  ⟨4791467,5007721⟩,
  ⟨4791069,5007339⟩,
  ⟨4790671,5006957⟩,
  ⟨4790274,5006576⟩,
  ⟨4789878,5006194⟩,
  ⟨4789481,5005814⟩,
  ⟨4789085,5005433⟩,
  ⟨4788690,5005053⟩,
  ⟨4788294,5004673⟩,
  ⟨4787899,5004294⟩,
  ⟨4787505,5003915⟩,
  ⟨4787110,5003536⟩,
  ⟨4786717,5003158⟩,
  ⟨4786323,5002780⟩,
  ⟨4785930,5002402⟩,
  ⟨4785537,5002025⟩,
  ⟨4785145,5001648⟩
]

theorem screenA606900Block00992_01024 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00992 screenA606900Boundary01024 screenA606900Rows00992_01024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 992 screenA606900Rows00992_01024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows00512_00576 : List CellEndpoint := screenA606900Rows00512_00544++screenA606900Rows00544_00576
theorem screenA606900Block00512_00576 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00512 screenA606900Boundary00576 screenA606900Rows00512_00576 :=
  screenA606900Block00512_00544.append screenA606900Block00544_00576

def screenA606900Rows00576_00640 : List CellEndpoint := screenA606900Rows00576_00608++screenA606900Rows00608_00640
theorem screenA606900Block00576_00640 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00576 screenA606900Boundary00640 screenA606900Rows00576_00640 :=
  screenA606900Block00576_00608.append screenA606900Block00608_00640

def screenA606900Rows00512_00640 : List CellEndpoint := screenA606900Rows00512_00576++screenA606900Rows00576_00640
theorem screenA606900Block00512_00640 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00512 screenA606900Boundary00640 screenA606900Rows00512_00640 :=
  screenA606900Block00512_00576.append screenA606900Block00576_00640

def screenA606900Rows00640_00704 : List CellEndpoint := screenA606900Rows00640_00672++screenA606900Rows00672_00704
theorem screenA606900Block00640_00704 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00640 screenA606900Boundary00704 screenA606900Rows00640_00704 :=
  screenA606900Block00640_00672.append screenA606900Block00672_00704

def screenA606900Rows00704_00768 : List CellEndpoint := screenA606900Rows00704_00736++screenA606900Rows00736_00768
theorem screenA606900Block00704_00768 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00704 screenA606900Boundary00768 screenA606900Rows00704_00768 :=
  screenA606900Block00704_00736.append screenA606900Block00736_00768

def screenA606900Rows00640_00768 : List CellEndpoint := screenA606900Rows00640_00704++screenA606900Rows00704_00768
theorem screenA606900Block00640_00768 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00640 screenA606900Boundary00768 screenA606900Rows00640_00768 :=
  screenA606900Block00640_00704.append screenA606900Block00704_00768

def screenA606900Rows00512_00768 : List CellEndpoint := screenA606900Rows00512_00640++screenA606900Rows00640_00768
theorem screenA606900Block00512_00768 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00512 screenA606900Boundary00768 screenA606900Rows00512_00768 :=
  screenA606900Block00512_00640.append screenA606900Block00640_00768

def screenA606900Rows00768_00832 : List CellEndpoint := screenA606900Rows00768_00800++screenA606900Rows00800_00832
theorem screenA606900Block00768_00832 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00768 screenA606900Boundary00832 screenA606900Rows00768_00832 :=
  screenA606900Block00768_00800.append screenA606900Block00800_00832

def screenA606900Rows00832_00896 : List CellEndpoint := screenA606900Rows00832_00864++screenA606900Rows00864_00896
theorem screenA606900Block00832_00896 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00832 screenA606900Boundary00896 screenA606900Rows00832_00896 :=
  screenA606900Block00832_00864.append screenA606900Block00864_00896

def screenA606900Rows00768_00896 : List CellEndpoint := screenA606900Rows00768_00832++screenA606900Rows00832_00896
theorem screenA606900Block00768_00896 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00768 screenA606900Boundary00896 screenA606900Rows00768_00896 :=
  screenA606900Block00768_00832.append screenA606900Block00832_00896

def screenA606900Rows00896_00960 : List CellEndpoint := screenA606900Rows00896_00928++screenA606900Rows00928_00960
theorem screenA606900Block00896_00960 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00896 screenA606900Boundary00960 screenA606900Rows00896_00960 :=
  screenA606900Block00896_00928.append screenA606900Block00928_00960

def screenA606900Rows00960_01024 : List CellEndpoint := screenA606900Rows00960_00992++screenA606900Rows00992_01024
theorem screenA606900Block00960_01024 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00960 screenA606900Boundary01024 screenA606900Rows00960_01024 :=
  screenA606900Block00960_00992.append screenA606900Block00992_01024

def screenA606900Rows00896_01024 : List CellEndpoint := screenA606900Rows00896_00960++screenA606900Rows00960_01024
theorem screenA606900Block00896_01024 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00896 screenA606900Boundary01024 screenA606900Rows00896_01024 :=
  screenA606900Block00896_00960.append screenA606900Block00960_01024

def screenA606900Rows00768_01024 : List CellEndpoint := screenA606900Rows00768_00896++screenA606900Rows00896_01024
theorem screenA606900Block00768_01024 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00768 screenA606900Boundary01024 screenA606900Rows00768_01024 :=
  screenA606900Block00768_00896.append screenA606900Block00896_01024

def screenA606900Rows00512_01024 : List CellEndpoint := screenA606900Rows00512_00768++screenA606900Rows00768_01024
theorem screenA606900Block00512_01024 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00512 screenA606900Boundary01024 screenA606900Rows00512_01024 :=
  screenA606900Block00512_00768.append screenA606900Block00768_01024

end V8.RealModel.ScreenGrid
