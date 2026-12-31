import V8Math.ScreenA537900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA537900Rows00512_00544 : List CellEndpoint := [
  ⟨5032397,5239710⟩,
  ⟨5031651,5238990⟩,
  ⟨5030906,5238271⟩,
  ⟨5030162,5237553⟩,
  ⟨5029419,5236837⟩,
  ⟨5028678,5236122⟩,
  ⟨5027938,5235408⟩,
  ⟨5027200,5234696⟩,
  ⟨5026463,5233985⟩,
  ⟨5025727,5233275⟩,
  ⟨5024992,5232566⟩,
  ⟨5024259,5231859⟩,
  ⟨5023527,5231153⟩,
  ⟨5022796,5230448⟩,
  ⟨5022067,5229744⟩,
  ⟨5021339,5229042⟩,
  ⟨5020612,5228341⟩,
  ⟨5019887,5227641⟩,
  ⟨5019162,5226942⟩,
  ⟨5018439,5226245⟩,
  ⟨5017718,5225549⟩,
  ⟨5016997,5224854⟩,
  ⟨5016278,5224160⟩,
  ⟨5015560,5223468⟩,
  ⟨5014843,5222776⟩,
  ⟨5014128,5222086⟩,
  ⟨5013414,5221397⟩,
  ⟨5012701,5220710⟩,
  ⟨5011989,5220023⟩,
  ⟨5011278,5219338⟩,
  ⟨5010569,5218654⟩,
  ⟨5009861,5217971⟩
]

theorem screenA537900Block00512_00544 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00512 screenA537900Boundary00544 screenA537900Rows00512_00544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 512 screenA537900Rows00512_00544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows00544_00576 : List CellEndpoint := [
  ⟨5009154,5217289⟩,
  ⟨5008448,5216608⟩,
  ⟨5007743,5215929⟩,
  ⟨5007040,5215250⟩,
  ⟨5006338,5214573⟩,
  ⟨5005637,5213897⟩,
  ⟨5004937,5213222⟩,
  ⟨5004239,5212549⟩,
  ⟨5003541,5211876⟩,
  ⟨5002845,5211205⟩,
  ⟨5002150,5210534⟩,
  ⟨5001456,5209865⟩,
  ⟨5000763,5209197⟩,
  ⟨5000071,5208530⟩,
  ⟨4999381,5207864⟩,
  ⟨4998692,5207200⟩,
  ⟨4998003,5206536⟩,
  ⟨4997316,5205874⟩,
  ⟨4996630,5205212⟩,
  ⟨4995946,5204552⟩,
  ⟨4995262,5203893⟩,
  ⟨4994579,5203235⟩,
  ⟨4993898,5202578⟩,
  ⟨4993218,5201922⟩,
  ⟨4992538,5201267⟩,
  ⟨4991860,5200613⟩,
  ⟨4991183,5199961⟩,
  ⟨4990507,5199309⟩,
  ⟨4989833,5198658⟩,
  ⟨4989159,5198009⟩,
  ⟨4988486,5197360⟩,
  ⟨4987815,5196713⟩
]

theorem screenA537900Block00544_00576 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00544 screenA537900Boundary00576 screenA537900Rows00544_00576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 544 screenA537900Rows00544_00576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows00576_00608 : List CellEndpoint := [
  ⟨4987144,5196067⟩,
  ⟨4986475,5195421⟩,
  ⟨4985807,5194777⟩,
  ⟨4985139,5194134⟩,
  ⟨4984473,5193492⟩,
  ⟨4983808,5192850⟩,
  ⟨4983144,5192210⟩,
  ⟨4982481,5191571⟩,
  ⟨4981819,5190933⟩,
  ⟨4981158,5190296⟩,
  ⟨4980498,5189660⟩,
  ⟨4979840,5189025⟩,
  ⟨4979182,5188391⟩,
  ⟨4978525,5187758⟩,
  ⟨4977869,5187126⟩,
  ⟨4977215,5186495⟩,
  ⟨4976561,5185865⟩,
  ⟨4975908,5185236⟩,
  ⟨4975257,5184608⟩,
  ⟨4974606,5183981⟩,
  ⟨4973957,5183355⟩,
  ⟨4973308,5182729⟩,
  ⟨4972660,5182105⟩,
  ⟨4972014,5181482⟩,
  ⟨4971368,5180860⟩,
  ⟨4970724,5180239⟩,
  ⟨4970080,5179619⟩,
  ⟨4969438,5178999⟩,
  ⟨4968796,5178381⟩,
  ⟨4968155,5177763⟩,
  ⟨4967516,5177147⟩,
  ⟨4966877,5176532⟩
]

theorem screenA537900Block00576_00608 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00576 screenA537900Boundary00608 screenA537900Rows00576_00608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 576 screenA537900Rows00576_00608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows00608_00640 : List CellEndpoint := [
  ⟨4966239,5175917⟩,
  ⟨4965603,5175303⟩,
  ⟨4964967,5174691⟩,
  ⟨4964332,5174079⟩,
  ⟨4963698,5173468⟩,
  ⟨4963065,5172858⟩,
  ⟨4962433,5172249⟩,
  ⟨4961802,5171641⟩,
  ⟨4961172,5171034⟩,
  ⟨4960543,5170428⟩,
  ⟨4959915,5169823⟩,
  ⟨4959288,5169219⟩,
  ⟨4958662,5168615⟩,
  ⟨4958037,5168013⟩,
  ⟨4957412,5167411⟩,
  ⟨4956789,5166810⟩,
  ⟨4956166,5166210⟩,
  ⟨4955545,5165611⟩,
  ⟨4954924,5165013⟩,
  ⟨4954304,5164416⟩,
  ⟨4953685,5163820⟩,
  ⟨4953067,5163225⟩,
  ⟨4952450,5162630⟩,
  ⟨4951834,5162037⟩,
  ⟨4951219,5161444⟩,
  ⟨4950605,5160852⟩,
  ⟨4949991,5160261⟩,
  ⟨4949379,5159671⟩,
  ⟨4948767,5159082⟩,
  ⟨4948156,5158493⟩,
  ⟨4947546,5157906⟩,
  ⟨4946937,5157319⟩
]

theorem screenA537900Block00608_00640 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00608 screenA537900Boundary00640 screenA537900Rows00608_00640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 608 screenA537900Rows00608_00640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows00640_00672 : List CellEndpoint := [
  ⟨4946329,5156733⟩,
  ⟨4945722,5156148⟩,
  ⟨4945116,5155564⟩,
  ⟨4944510,5154981⟩,
  ⟨4943906,5154398⟩,
  ⟨4943302,5153817⟩,
  ⟨4942699,5153236⟩,
  ⟨4942097,5152656⟩,
  ⟨4941496,5152077⟩,
  ⟨4940895,5151499⟩,
  ⟨4940296,5150921⟩,
  ⟨4939697,5150345⟩,
  ⟨4939100,5149769⟩,
  ⟨4938503,5149194⟩,
  ⟨4937907,5148620⟩,
  ⟨4937312,5148047⟩,
  ⟨4936717,5147474⟩,
  ⟨4936124,5146902⟩,
  ⟨4935531,5146332⟩,
  ⟨4934939,5145762⟩,
  ⟨4934348,5145192⟩,
  ⟨4933758,5144624⟩,
  ⟨4933169,5144056⟩,
  ⟨4932580,5143489⟩,
  ⟨4931992,5142923⟩,
  ⟨4931405,5142358⟩,
  ⟨4930819,5141794⟩,
  ⟨4930234,5141230⟩,
  ⟨4929650,5140667⟩,
  ⟨4929066,5140105⟩,
  ⟨4928483,5139544⟩,
  ⟨4927901,5138983⟩
]

theorem screenA537900Block00640_00672 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00640 screenA537900Boundary00672 screenA537900Rows00640_00672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 640 screenA537900Rows00640_00672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows00672_00704 : List CellEndpoint := [
  ⟨4927320,5138423⟩,
  ⟨4926739,5137864⟩,
  ⟨4926160,5137306⟩,
  ⟨4925581,5136749⟩,
  ⟨4925003,5136192⟩,
  ⟨4924425,5135636⟩,
  ⟨4923849,5135081⟩,
  ⟨4923273,5134526⟩,
  ⟨4922698,5133973⟩,
  ⟨4922124,5133420⟩,
  ⟨4921551,5132868⟩,
  ⟨4920978,5132316⟩,
  ⟨4920406,5131766⟩,
  ⟨4919835,5131216⟩,
  ⟨4919265,5130667⟩,
  ⟨4918696,5130118⟩,
  ⟨4918127,5129571⟩,
  ⟨4917559,5129024⟩,
  ⟨4916992,5128478⟩,
  ⟨4916425,5127932⟩,
  ⟨4915860,5127388⟩,
  ⟨4915295,5126844⟩,
  ⟨4914730,5126301⟩,
  ⟨4914167,5125758⟩,
  ⟨4913604,5125216⟩,
  ⟨4913042,5124675⟩,
  ⟨4912481,5124135⟩,
  ⟨4911921,5123595⟩,
  ⟨4911361,5123057⟩,
  ⟨4910802,5122518⟩,
  ⟨4910244,5121981⟩,
  ⟨4909686,5121444⟩
]

theorem screenA537900Block00672_00704 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00672 screenA537900Boundary00704 screenA537900Rows00672_00704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 672 screenA537900Rows00672_00704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows00704_00736 : List CellEndpoint := [
  ⟨4909130,5120908⟩,
  ⟨4908574,5120373⟩,
  ⟨4908018,5119838⟩,
  ⟨4907464,5119304⟩,
  ⟨4906910,5118771⟩,
  ⟨4906357,5118239⟩,
  ⟨4905804,5117707⟩,
  ⟨4905253,5117176⟩,
  ⟨4904702,5116645⟩,
  ⟨4904151,5116116⟩,
  ⟨4903602,5115587⟩,
  ⟨4903053,5115058⟩,
  ⟨4902505,5114531⟩,
  ⟨4901957,5114004⟩,
  ⟨4901411,5113477⟩,
  ⟨4900865,5112952⟩,
  ⟨4900319,5112427⟩,
  ⟨4899775,5111903⟩,
  ⟨4899231,5111379⟩,
  ⟨4898688,5110856⟩,
  ⟨4898145,5110334⟩,
  ⟨4897603,5109813⟩,
  ⟨4897062,5109292⟩,
  ⟨4896522,5108771⟩,
  ⟨4895982,5108252⟩,
  ⟨4895443,5107733⟩,
  ⟨4894904,5107215⟩,
  ⟨4894367,5106697⟩,
  ⟨4893830,5106180⟩,
  ⟨4893293,5105664⟩,
  ⟨4892758,5105149⟩,
  ⟨4892223,5104634⟩
]

theorem screenA537900Block00704_00736 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00704 screenA537900Boundary00736 screenA537900Rows00704_00736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 704 screenA537900Rows00704_00736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows00736_00768 : List CellEndpoint := [
  ⟨4891688,5104119⟩,
  ⟨4891155,5103606⟩,
  ⟨4890622,5103093⟩,
  ⟨4890089,5102580⟩,
  ⟨4889558,5102069⟩,
  ⟨4889027,5101558⟩,
  ⟨4888496,5101047⟩,
  ⟨4887967,5100538⟩,
  ⟨4887438,5100028⟩,
  ⟨4886909,5099520⟩,
  ⟨4886381,5099012⟩,
  ⟨4885854,5098505⟩,
  ⟨4885328,5097998⟩,
  ⟨4884802,5097492⟩,
  ⟨4884277,5096987⟩,
  ⟨4883753,5096482⟩,
  ⟨4883229,5095978⟩,
  ⟨4882706,5095475⟩,
  ⟨4882183,5094972⟩,
  ⟨4881661,5094470⟩,
  ⟨4881140,5093968⟩,
  ⟨4880619,5093467⟩,
  ⟨4880099,5092967⟩,
  ⟨4879580,5092467⟩,
  ⟨4879061,5091968⟩,
  ⟨4878543,5091469⟩,
  ⟨4878026,5090971⟩,
  ⟨4877509,5090474⟩,
  ⟨4876993,5089977⟩,
  ⟨4876477,5089481⟩,
  ⟨4875962,5088986⟩,
  ⟨4875448,5088491⟩
]

theorem screenA537900Block00736_00768 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00736 screenA537900Boundary00768 screenA537900Rows00736_00768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 736 screenA537900Rows00736_00768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows00768_00800 : List CellEndpoint := [
  ⟨4874934,5087997⟩,
  ⟨4874421,5087503⟩,
  ⟨4873908,5087010⟩,
  ⟨4873397,5086517⟩,
  ⟨4872885,5086026⟩,
  ⟨4872375,5085534⟩,
  ⟨4871865,5085043⟩,
  ⟨4871355,5084553⟩,
  ⟨4870846,5084064⟩,
  ⟨4870338,5083575⟩,
  ⟨4869830,5083086⟩,
  ⟨4869323,5082599⟩,
  ⟨4868817,5082111⟩,
  ⟨4868311,5081625⟩,
  ⟨4867806,5081139⟩,
  ⟨4867301,5080653⟩,
  ⟨4866797,5080168⟩,
  ⟨4866294,5079684⟩,
  ⟨4865791,5079200⟩,
  ⟨4865289,5078717⟩,
  ⟨4864787,5078235⟩,
  ⟨4864286,5077753⟩,
  ⟨4863786,5077271⟩,
  ⟨4863286,5076790⟩,
  ⟨4862786,5076310⟩,
  ⟨4862288,5075830⟩,
  ⟨4861789,5075351⟩,
  ⟨4861292,5074872⟩,
  ⟨4860795,5074394⟩,
  ⟨4860298,5073917⟩,
  ⟨4859802,5073440⟩,
  ⟨4859307,5072963⟩
]

theorem screenA537900Block00768_00800 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00768 screenA537900Boundary00800 screenA537900Rows00768_00800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 768 screenA537900Rows00768_00800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows00800_00832 : List CellEndpoint := [
  ⟨4858812,5072487⟩,
  ⟨4858318,5072012⟩,
  ⟨4857825,5071537⟩,
  ⟨4857332,5071063⟩,
  ⟨4856839,5070589⟩,
  ⟨4856347,5070116⟩,
  ⟨4855856,5069644⟩,
  ⟨4855365,5069172⟩,
  ⟨4854875,5068700⟩,
  ⟨4854386,5068229⟩,
  ⟨4853897,5067759⟩,
  ⟨4853408,5067289⟩,
  ⟨4852920,5066820⟩,
  ⟨4852433,5066351⟩,
  ⟨4851946,5065883⟩,
  ⟨4851460,5065415⟩,
  ⟨4850974,5064948⟩,
  ⟨4850489,5064481⟩,
  ⟨4850004,5064015⟩,
  ⟨4849520,5063549⟩,
  ⟨4849036,5063084⟩,
  ⟨4848553,5062620⟩,
  ⟨4848071,5062156⟩,
  ⟨4847589,5061692⟩,
  ⟨4847107,5061229⟩,
  ⟨4846627,5060767⟩,
  ⟨4846146,5060305⟩,
  ⟨4845667,5059844⟩,
  ⟨4845187,5059383⟩,
  ⟨4844709,5058922⟩,
  ⟨4844230,5058463⟩,
  ⟨4843753,5058003⟩
]

theorem screenA537900Block00800_00832 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00800 screenA537900Boundary00832 screenA537900Rows00800_00832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 800 screenA537900Rows00800_00832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows00832_00864 : List CellEndpoint := [
  ⟨4843276,5057544⟩,
  ⟨4842799,5057086⟩,
  ⟨4842323,5056628⟩,
  ⟨4841847,5056171⟩,
  ⟨4841372,5055714⟩,
  ⟨4840898,5055258⟩,
  ⟨4840424,5054802⟩,
  ⟨4839951,5054347⟩,
  ⟨4839478,5053892⟩,
  ⟨4839005,5053438⟩,
  ⟨4838533,5052984⟩,
  ⟨4838062,5052531⟩,
  ⟨4837591,5052078⟩,
  ⟨4837121,5051626⟩,
  ⟨4836651,5051174⟩,
  ⟨4836182,5050723⟩,
  ⟨4835713,5050272⟩,
  ⟨4835245,5049822⟩,
  ⟨4834777,5049372⟩,
  ⟨4834310,5048923⟩,
  ⟨4833843,5048474⟩,
  ⟨4833377,5048026⟩,
  ⟨4832911,5047578⟩,
  ⟨4832446,5047131⟩,
  ⟨4831981,5046684⟩,
  ⟨4831516,5046238⟩,
  ⟨4831053,5045792⟩,
  ⟨4830589,5045346⟩,
  ⟨4830127,5044901⟩,
  ⟨4829664,5044457⟩,
  ⟨4829203,5044013⟩,
  ⟨4828741,5043569⟩
]

theorem screenA537900Block00832_00864 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00832 screenA537900Boundary00864 screenA537900Rows00832_00864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 832 screenA537900Rows00832_00864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows00864_00896 : List CellEndpoint := [
  ⟨4828281,5043127⟩,
  ⟨4827820,5042684⟩,
  ⟨4827361,5042242⟩,
  ⟨4826901,5041800⟩,
  ⟨4826442,5041359⟩,
  ⟨4825984,5040919⟩,
  ⟨4825526,5040479⟩,
  ⟨4825069,5040039⟩,
  ⟨4824612,5039600⟩,
  ⟨4824156,5039161⟩,
  ⟨4823700,5038723⟩,
  ⟨4823244,5038285⟩,
  ⟨4822789,5037847⟩,
  ⟨4822335,5037411⟩,
  ⟨4821881,5036974⟩,
  ⟨4821427,5036538⟩,
  ⟨4820974,5036103⟩,
  ⟨4820522,5035668⟩,
  ⟨4820070,5035233⟩,
  ⟨4819618,5034799⟩,
  ⟨4819167,5034365⟩,
  ⟨4818716,5033932⟩,
  ⟨4818266,5033499⟩,
  ⟨4817816,5033067⟩,
  ⟨4817367,5032635⟩,
  ⟨4816918,5032204⟩,
  ⟨4816470,5031773⟩,
  ⟨4816022,5031342⟩,
  ⟨4815575,5030912⟩,
  ⟨4815128,5030483⟩,
  ⟨4814681,5030053⟩,
  ⟨4814235,5029625⟩
]

theorem screenA537900Block00864_00896 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00864 screenA537900Boundary00896 screenA537900Rows00864_00896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 864 screenA537900Rows00864_00896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows00896_00928 : List CellEndpoint := [
  ⟨4813789,5029197⟩,
  ⟨4813344,5028769⟩,
  ⟨4812900,5028341⟩,
  ⟨4812455,5027914⟩,
  ⟨4812012,5027488⟩,
  ⟨4811568,5027062⟩,
  ⟨4811126,5026636⟩,
  ⟨4810683,5026211⟩,
  ⟨4810241,5025786⟩,
  ⟨4809800,5025362⟩,
  ⟨4809359,5024938⟩,
  ⟨4808918,5024515⟩,
  ⟨4808478,5024092⟩,
  ⟨4808038,5023669⟩,
  ⟨4807599,5023247⟩,
  ⟨4807160,5022825⟩,
  ⟨4806722,5022404⟩,
  ⟨4806284,5021983⟩,
  ⟨4805847,5021563⟩,
  ⟨4805409,5021143⟩,
  ⟨4804973,5020723⟩,
  ⟨4804537,5020304⟩,
  ⟨4804101,5019885⟩,
  ⟨4803666,5019467⟩,
  ⟨4803231,5019049⟩,
  ⟨4802796,5018632⟩,
  ⟨4802363,5018215⟩,
  ⟨4801929,5017798⟩,
  ⟨4801496,5017382⟩,
  ⟨4801063,5016966⟩,
  ⟨4800631,5016551⟩,
  ⟨4800199,5016136⟩
]

theorem screenA537900Block00896_00928 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00896 screenA537900Boundary00928 screenA537900Rows00896_00928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 896 screenA537900Rows00896_00928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows00928_00960 : List CellEndpoint := [
  ⟨4799768,5015721⟩,
  ⟨4799337,5015307⟩,
  ⟨4798906,5014893⟩,
  ⟨4798476,5014480⟩,
  ⟨4798047,5014067⟩,
  ⟨4797617,5013655⟩,
  ⟨4797188,5013243⟩,
  ⟨4796760,5012831⟩,
  ⟨4796332,5012420⟩,
  ⟨4795904,5012009⟩,
  ⟨4795477,5011599⟩,
  ⟨4795051,5011189⟩,
  ⟨4794624,5010779⟩,
  ⟨4794198,5010370⟩,
  ⟨4793773,5009961⟩,
  ⟨4793348,5009553⟩,
  ⟨4792923,5009145⟩,
  ⟨4792499,5008737⟩,
  ⟨4792075,5008330⟩,
  ⟨4791652,5007923⟩,
  ⟨4791229,5007517⟩,
  ⟨4790806,5007111⟩,
  ⟨4790384,5006705⟩,
  ⟨4789962,5006300⟩,
  ⟨4789541,5005895⟩,
  ⟨4789120,5005491⟩,
  ⟨4788700,5005086⟩,
  ⟨4788279,5004683⟩,
  ⟨4787860,5004280⟩,
  ⟨4787440,5003877⟩,
  ⟨4787021,5003474⟩,
  ⟨4786603,5003072⟩
]

theorem screenA537900Block00928_00960 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00928 screenA537900Boundary00960 screenA537900Rows00928_00960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 928 screenA537900Rows00928_00960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows00960_00992 : List CellEndpoint := [
  ⟨4786185,5002671⟩,
  ⟨4785767,5002269⟩,
  ⟨4785350,5001868⟩,
  ⟨4784933,5001468⟩,
  ⟨4784516,5001068⟩,
  ⟨4784100,5000668⟩,
  ⟨4783685,5000269⟩,
  ⟨4783269,4999870⟩,
  ⟨4782854,4999471⟩,
  ⟨4782440,4999073⟩,
  ⟨4782026,4998675⟩,
  ⟨4781612,4998278⟩,
  ⟨4781199,4997880⟩,
  ⟨4780786,4997484⟩,
  ⟨4780373,4997087⟩,
  ⟨4779961,4996692⟩,
  ⟨4779549,4996296⟩,
  ⟨4779138,4995901⟩,
  ⟨4778727,4995506⟩,
  ⟨4778316,4995112⟩,
  ⟨4777906,4994718⟩,
  ⟨4777496,4994324⟩,
  ⟨4777086,4993930⟩,
  ⟨4776677,4993538⟩,
  ⟨4776269,4993145⟩,
  ⟨4775860,4992753⟩,
  ⟨4775452,4992361⟩,
  ⟨4775045,4991969⟩,
  ⟨4774638,4991578⟩,
  ⟨4774231,4991188⟩,
  ⟨4773824,4990797⟩,
  ⟨4773418,4990407⟩
]

theorem screenA537900Block00960_00992 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00960 screenA537900Boundary00992 screenA537900Rows00960_00992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 960 screenA537900Rows00960_00992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows00992_01024 : List CellEndpoint := [
  ⟨4773013,4990018⟩,
  ⟨4772607,4989628⟩,
  ⟨4772203,4989239⟩,
  ⟨4771798,4988851⟩,
  ⟨4771394,4988463⟩,
  ⟨4770990,4988075⟩,
  ⟨4770587,4987687⟩,
  ⟨4770184,4987300⟩,
  ⟨4769781,4986914⟩,
  ⟨4769379,4986527⟩,
  ⟨4768977,4986141⟩,
  ⟨4768575,4985756⟩,
  ⟨4768174,4985370⟩,
  ⟨4767773,4984985⟩,
  ⟨4767373,4984601⟩,
  ⟨4766972,4984216⟩,
  ⟨4766573,4983833⟩,
  ⟨4766173,4983449⟩,
  ⟨4765774,4983066⟩,
  ⟨4765376,4982683⟩,
  ⟨4764977,4982301⟩,
  ⟨4764580,4981918⟩,
  ⟨4764182,4981537⟩,
  ⟨4763785,4981155⟩,
  ⟨4763388,4980774⟩,
  ⟨4762992,4980393⟩,
  ⟨4762595,4980013⟩,
  ⟨4762200,4979633⟩,
  ⟨4761804,4979253⟩,
  ⟨4761409,4978874⟩,
  ⟨4761015,4978495⟩,
  ⟨4760620,4978116⟩
]

theorem screenA537900Block00992_01024 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00992 screenA537900Boundary01024 screenA537900Rows00992_01024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 992 screenA537900Rows00992_01024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows00512_00576 : List CellEndpoint := screenA537900Rows00512_00544++screenA537900Rows00544_00576
theorem screenA537900Block00512_00576 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00512 screenA537900Boundary00576 screenA537900Rows00512_00576 :=
  screenA537900Block00512_00544.append screenA537900Block00544_00576

def screenA537900Rows00576_00640 : List CellEndpoint := screenA537900Rows00576_00608++screenA537900Rows00608_00640
theorem screenA537900Block00576_00640 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00576 screenA537900Boundary00640 screenA537900Rows00576_00640 :=
  screenA537900Block00576_00608.append screenA537900Block00608_00640

def screenA537900Rows00512_00640 : List CellEndpoint := screenA537900Rows00512_00576++screenA537900Rows00576_00640
theorem screenA537900Block00512_00640 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00512 screenA537900Boundary00640 screenA537900Rows00512_00640 :=
  screenA537900Block00512_00576.append screenA537900Block00576_00640

def screenA537900Rows00640_00704 : List CellEndpoint := screenA537900Rows00640_00672++screenA537900Rows00672_00704
theorem screenA537900Block00640_00704 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00640 screenA537900Boundary00704 screenA537900Rows00640_00704 :=
  screenA537900Block00640_00672.append screenA537900Block00672_00704

def screenA537900Rows00704_00768 : List CellEndpoint := screenA537900Rows00704_00736++screenA537900Rows00736_00768
theorem screenA537900Block00704_00768 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00704 screenA537900Boundary00768 screenA537900Rows00704_00768 :=
  screenA537900Block00704_00736.append screenA537900Block00736_00768

def screenA537900Rows00640_00768 : List CellEndpoint := screenA537900Rows00640_00704++screenA537900Rows00704_00768
theorem screenA537900Block00640_00768 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00640 screenA537900Boundary00768 screenA537900Rows00640_00768 :=
  screenA537900Block00640_00704.append screenA537900Block00704_00768

def screenA537900Rows00512_00768 : List CellEndpoint := screenA537900Rows00512_00640++screenA537900Rows00640_00768
theorem screenA537900Block00512_00768 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00512 screenA537900Boundary00768 screenA537900Rows00512_00768 :=
  screenA537900Block00512_00640.append screenA537900Block00640_00768

def screenA537900Rows00768_00832 : List CellEndpoint := screenA537900Rows00768_00800++screenA537900Rows00800_00832
theorem screenA537900Block00768_00832 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00768 screenA537900Boundary00832 screenA537900Rows00768_00832 :=
  screenA537900Block00768_00800.append screenA537900Block00800_00832

def screenA537900Rows00832_00896 : List CellEndpoint := screenA537900Rows00832_00864++screenA537900Rows00864_00896
theorem screenA537900Block00832_00896 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00832 screenA537900Boundary00896 screenA537900Rows00832_00896 :=
  screenA537900Block00832_00864.append screenA537900Block00864_00896

def screenA537900Rows00768_00896 : List CellEndpoint := screenA537900Rows00768_00832++screenA537900Rows00832_00896
theorem screenA537900Block00768_00896 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00768 screenA537900Boundary00896 screenA537900Rows00768_00896 :=
  screenA537900Block00768_00832.append screenA537900Block00832_00896

def screenA537900Rows00896_00960 : List CellEndpoint := screenA537900Rows00896_00928++screenA537900Rows00928_00960
theorem screenA537900Block00896_00960 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00896 screenA537900Boundary00960 screenA537900Rows00896_00960 :=
  screenA537900Block00896_00928.append screenA537900Block00928_00960

def screenA537900Rows00960_01024 : List CellEndpoint := screenA537900Rows00960_00992++screenA537900Rows00992_01024
theorem screenA537900Block00960_01024 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00960 screenA537900Boundary01024 screenA537900Rows00960_01024 :=
  screenA537900Block00960_00992.append screenA537900Block00992_01024

def screenA537900Rows00896_01024 : List CellEndpoint := screenA537900Rows00896_00960++screenA537900Rows00960_01024
theorem screenA537900Block00896_01024 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00896 screenA537900Boundary01024 screenA537900Rows00896_01024 :=
  screenA537900Block00896_00960.append screenA537900Block00960_01024

def screenA537900Rows00768_01024 : List CellEndpoint := screenA537900Rows00768_00896++screenA537900Rows00896_01024
theorem screenA537900Block00768_01024 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00768 screenA537900Boundary01024 screenA537900Rows00768_01024 :=
  screenA537900Block00768_00896.append screenA537900Block00896_01024

def screenA537900Rows00512_01024 : List CellEndpoint := screenA537900Rows00512_00768++screenA537900Rows00768_01024
theorem screenA537900Block00512_01024 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00512 screenA537900Boundary01024 screenA537900Rows00512_01024 :=
  screenA537900Block00512_00768.append screenA537900Block00768_01024

end V8.RealModel.ScreenGrid
