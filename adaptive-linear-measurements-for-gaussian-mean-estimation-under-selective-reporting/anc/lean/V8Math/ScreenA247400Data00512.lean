import V8Math.ScreenA247400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA247400Rows00512_00544 : List CellEndpoint := [
  ⟨4872080,5085501⟩,
  ⟨4871310,5084760⟩,
  ⟨4870543,5084021⟩,
  ⟨4869776,5083283⟩,
  ⟨4869011,5082546⟩,
  ⟨4868247,5081811⟩,
  ⟨4867484,5081077⟩,
  ⟨4866723,5080344⟩,
  ⟨4865963,5079613⟩,
  ⟨4865205,5078883⟩,
  ⟨4864448,5078154⟩,
  ⟨4863692,5077427⟩,
  ⟨4862938,5076700⟩,
  ⟨4862185,5075976⟩,
  ⟨4861433,5075252⟩,
  ⟨4860682,5074530⟩,
  ⟨4859933,5073809⟩,
  ⟨4859185,5073089⟩,
  ⟨4858439,5072370⟩,
  ⟨4857694,5071653⟩,
  ⟨4856950,5070937⟩,
  ⟨4856207,5070222⟩,
  ⟨4855466,5069509⟩,
  ⟨4854726,5068797⟩,
  ⟨4853987,5068085⟩,
  ⟨4853249,5067376⟩,
  ⟨4852513,5066667⟩,
  ⟨4851778,5065960⟩,
  ⟨4851044,5065254⟩,
  ⟨4850312,5064549⟩,
  ⟨4849580,5063845⟩,
  ⟨4848850,5063143⟩
]

theorem screenA247400Block00512_00544 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00512 screenA247400Boundary00544 screenA247400Rows00512_00544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 512 screenA247400Rows00512_00544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows00544_00576 : List CellEndpoint := [
  ⟨4848122,5062441⟩,
  ⟨4847394,5061741⟩,
  ⟨4846668,5061042⟩,
  ⟨4845943,5060345⟩,
  ⟨4845219,5059648⟩,
  ⟨4844496,5058953⟩,
  ⟨4843775,5058259⟩,
  ⟨4843054,5057566⟩,
  ⟨4842335,5056874⟩,
  ⟨4841618,5056183⟩,
  ⟨4840901,5055494⟩,
  ⟨4840186,5054805⟩,
  ⟨4839471,5054118⟩,
  ⟨4838758,5053432⟩,
  ⟨4838046,5052747⟩,
  ⟨4837336,5052063⟩,
  ⟨4836626,5051381⟩,
  ⟨4835918,5050699⟩,
  ⟨4835211,5050019⟩,
  ⟨4834505,5049340⟩,
  ⟨4833800,5048661⟩,
  ⟨4833096,5047984⟩,
  ⟨4832393,5047308⟩,
  ⟨4831692,5046634⟩,
  ⟨4830992,5045960⟩,
  ⟨4830292,5045287⟩,
  ⟨4829594,5044616⟩,
  ⟨4828897,5043946⟩,
  ⟨4828202,5043276⟩,
  ⟨4827507,5042608⟩,
  ⟨4826813,5041941⟩,
  ⟨4826121,5041275⟩
]

theorem screenA247400Block00544_00576 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00544 screenA247400Boundary00576 screenA247400Rows00544_00576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 544 screenA247400Rows00544_00576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows00576_00608 : List CellEndpoint := [
  ⟨4825430,5040610⟩,
  ⟨4824739,5039946⟩,
  ⟨4824050,5039283⟩,
  ⟨4823362,5038621⟩,
  ⟨4822675,5037961⟩,
  ⟨4821989,5037301⟩,
  ⟨4821305,5036642⟩,
  ⟨4820621,5035985⟩,
  ⟨4819938,5035328⟩,
  ⟨4819257,5034673⟩,
  ⟨4818576,5034019⟩,
  ⟨4817897,5033365⟩,
  ⟨4817219,5032713⟩,
  ⟨4816542,5032061⟩,
  ⟨4815865,5031411⟩,
  ⟨4815190,5030762⟩,
  ⟨4814516,5030114⟩,
  ⟨4813843,5029466⟩,
  ⟨4813171,5028820⟩,
  ⟨4812500,5028175⟩,
  ⟨4811830,5027531⟩,
  ⟨4811161,5026888⟩,
  ⟨4810494,5026245⟩,
  ⟨4809827,5025604⟩,
  ⟨4809161,5024964⟩,
  ⟨4808496,5024325⟩,
  ⟨4807832,5023687⟩,
  ⟨4807170,5023049⟩,
  ⟨4806508,5022413⟩,
  ⟨4805847,5021778⟩,
  ⟨4805188,5021143⟩,
  ⟨4804529,5020510⟩
]

theorem screenA247400Block00576_00608 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00576 screenA247400Boundary00608 screenA247400Rows00576_00608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 576 screenA247400Rows00576_00608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows00608_00640 : List CellEndpoint := [
  ⟨4803871,5019878⟩,
  ⟨4803214,5019246⟩,
  ⟨4802559,5018616⟩,
  ⟨4801904,5017986⟩,
  ⟨4801250,5017358⟩,
  ⟨4800597,5016730⟩,
  ⟨4799946,5016104⟩,
  ⟨4799295,5015478⟩,
  ⟨4798645,5014853⟩,
  ⟨4797996,5014229⟩,
  ⟨4797348,5013606⟩,
  ⟨4796701,5012985⟩,
  ⟨4796055,5012364⟩,
  ⟨4795410,5011743⟩,
  ⟨4794766,5011124⟩,
  ⟨4794123,5010506⟩,
  ⟨4793481,5009889⟩,
  ⟨4792840,5009272⟩,
  ⟨4792200,5008657⟩,
  ⟨4791560,5008042⟩,
  ⟨4790922,5007429⟩,
  ⟨4790285,5006816⟩,
  ⟨4789648,5006204⟩,
  ⟨4789012,5005593⟩,
  ⟨4788378,5004983⟩,
  ⟨4787744,5004374⟩,
  ⟨4787111,5003766⟩,
  ⟨4786479,5003159⟩,
  ⟨4785848,5002552⟩,
  ⟨4785218,5001946⟩,
  ⟨4784589,5001342⟩,
  ⟨4783961,5000738⟩
]

theorem screenA247400Block00608_00640 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00608 screenA247400Boundary00640 screenA247400Rows00608_00640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 608 screenA247400Rows00608_00640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows00640_00672 : List CellEndpoint := [
  ⟨4783334,5000135⟩,
  ⟨4782707,4999533⟩,
  ⟨4782082,4998932⟩,
  ⟨4781457,4998331⟩,
  ⟨4780833,4997732⟩,
  ⟨4780210,4997133⟩,
  ⟨4779588,4996536⟩,
  ⟨4778967,4995939⟩,
  ⟨4778347,4995343⟩,
  ⟨4777728,4994747⟩,
  ⟨4777109,4994153⟩,
  ⟨4776492,4993560⟩,
  ⟨4775875,4992967⟩,
  ⟨4775259,4992375⟩,
  ⟨4774644,4991784⟩,
  ⟨4774030,4991194⟩,
  ⟨4773417,4990605⟩,
  ⟨4772805,4990016⟩,
  ⟨4772193,4989429⟩,
  ⟨4771583,4988842⟩,
  ⟨4770973,4988256⟩,
  ⟨4770364,4987671⟩,
  ⟨4769756,4987087⟩,
  ⟨4769148,4986503⟩,
  ⟨4768542,4985920⟩,
  ⟨4767936,4985339⟩,
  ⟨4767332,4984757⟩,
  ⟨4766728,4984177⟩,
  ⟨4766125,4983598⟩,
  ⟨4765522,4983019⟩,
  ⟨4764921,4982441⟩,
  ⟨4764320,4981864⟩
]

theorem screenA247400Block00640_00672 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00640 screenA247400Boundary00672 screenA247400Rows00640_00672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 640 screenA247400Rows00640_00672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows00672_00704 : List CellEndpoint := [
  ⟨4763721,4981288⟩,
  ⟨4763122,4980713⟩,
  ⟨4762524,4980138⟩,
  ⟨4761926,4979564⟩,
  ⟨4761330,4978991⟩,
  ⟨4760734,4978419⟩,
  ⟨4760139,4977847⟩,
  ⟨4759545,4977276⟩,
  ⟨4758952,4976707⟩,
  ⟨4758359,4976137⟩,
  ⟨4757768,4975569⟩,
  ⟨4757177,4975001⟩,
  ⟨4756587,4974435⟩,
  ⟨4755998,4973868⟩,
  ⟨4755409,4973303⟩,
  ⟨4754821,4972739⟩,
  ⟨4754234,4972175⟩,
  ⟨4753648,4971612⟩,
  ⟨4753063,4971049⟩,
  ⟨4752478,4970488⟩,
  ⟨4751895,4969927⟩,
  ⟨4751312,4969367⟩,
  ⟨4750729,4968808⟩,
  ⟨4750148,4968249⟩,
  ⟨4749567,4967692⟩,
  ⟨4748987,4967135⟩,
  ⟨4748408,4966578⟩,
  ⟨4747830,4966023⟩,
  ⟨4747252,4965468⟩,
  ⟨4746675,4964914⟩,
  ⟨4746099,4964360⟩,
  ⟨4745524,4963808⟩
]

theorem screenA247400Block00672_00704 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00672 screenA247400Boundary00704 screenA247400Rows00672_00704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 672 screenA247400Rows00672_00704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows00704_00736 : List CellEndpoint := [
  ⟨4744949,4963256⟩,
  ⟨4744375,4962705⟩,
  ⟨4743802,4962154⟩,
  ⟨4743230,4961605⟩,
  ⟨4742658,4961056⟩,
  ⟨4742087,4960507⟩,
  ⟨4741517,4959960⟩,
  ⟨4740948,4959413⟩,
  ⟨4740379,4958867⟩,
  ⟨4739811,4958321⟩,
  ⟨4739244,4957777⟩,
  ⟨4738677,4957233⟩,
  ⟨4738111,4956689⟩,
  ⟨4737546,4956147⟩,
  ⟨4736982,4955605⟩,
  ⟨4736419,4955064⟩,
  ⟨4735856,4954523⟩,
  ⟨4735294,4953983⟩,
  ⟨4734732,4953444⟩,
  ⟨4734171,4952906⟩,
  ⟨4733611,4952368⟩,
  ⟨4733052,4951831⟩,
  ⟨4732494,4951295⟩,
  ⟨4731936,4950759⟩,
  ⟨4731379,4950224⟩,
  ⟨4730822,4949690⟩,
  ⟨4730266,4949156⟩,
  ⟨4729711,4948623⟩,
  ⟨4729157,4948091⟩,
  ⟨4728603,4947559⟩,
  ⟨4728050,4947028⟩,
  ⟨4727498,4946498⟩
]

theorem screenA247400Block00704_00736 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00704 screenA247400Boundary00736 screenA247400Rows00704_00736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 704 screenA247400Rows00704_00736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows00736_00768 : List CellEndpoint := [
  ⟨4726946,4945968⟩,
  ⟨4726395,4945439⟩,
  ⟨4725845,4944911⟩,
  ⟨4725296,4944383⟩,
  ⟨4724747,4943857⟩,
  ⟨4724199,4943330⟩,
  ⟨4723651,4942805⟩,
  ⟨4723104,4942280⟩,
  ⟨4722558,4941755⟩,
  ⟨4722013,4941232⟩,
  ⟨4721468,4940709⟩,
  ⟨4720924,4940186⟩,
  ⟨4720380,4939665⟩,
  ⟨4719838,4939144⟩,
  ⟨4719295,4938623⟩,
  ⟨4718754,4938103⟩,
  ⟨4718213,4937584⟩,
  ⟨4717673,4937066⟩,
  ⟨4717134,4936548⟩,
  ⟨4716595,4936031⟩,
  ⟨4716057,4935514⟩,
  ⟨4715519,4934998⟩,
  ⟨4714982,4934483⟩,
  ⟨4714446,4933968⟩,
  ⟨4713910,4933454⟩,
  ⟨4713376,4932940⟩,
  ⟨4712841,4932428⟩,
  ⟨4712308,4931915⟩,
  ⟨4711775,4931404⟩,
  ⟨4711242,4930893⟩,
  ⟨4710711,4930382⟩,
  ⟨4710180,4929873⟩
]

theorem screenA247400Block00736_00768 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00736 screenA247400Boundary00768 screenA247400Rows00736_00768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 736 screenA247400Rows00736_00768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows00768_00800 : List CellEndpoint := [
  ⟨4709649,4929364⟩,
  ⟨4709119,4928855⟩,
  ⟨4708590,4928347⟩,
  ⟨4708062,4927840⟩,
  ⟨4707534,4927333⟩,
  ⟨4707007,4926827⟩,
  ⟨4706480,4926322⟩,
  ⟨4705954,4925817⟩,
  ⟨4705428,4925313⟩,
  ⟨4704904,4924809⟩,
  ⟨4704380,4924306⟩,
  ⟨4703856,4923804⟩,
  ⟨4703333,4923302⟩,
  ⟨4702811,4922800⟩,
  ⟨4702289,4922300⟩,
  ⟨4701768,4921800⟩,
  ⟨4701248,4921300⟩,
  ⟨4700728,4920801⟩,
  ⟨4700208,4920303⟩,
  ⟨4699690,4919805⟩,
  ⟨4699172,4919308⟩,
  ⟨4698654,4918812⟩,
  ⟨4698137,4918316⟩,
  ⟨4697621,4917820⟩,
  ⟨4697106,4917326⟩,
  ⟨4696591,4916831⟩,
  ⟨4696076,4916338⟩,
  ⟨4695562,4915845⟩,
  ⟨4695049,4915352⟩,
  ⟨4694536,4914860⟩,
  ⟨4694024,4914369⟩,
  ⟨4693513,4913878⟩
]

theorem screenA247400Block00768_00800 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00768 screenA247400Boundary00800 screenA247400Rows00768_00800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 768 screenA247400Rows00768_00800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows00800_00832 : List CellEndpoint := [
  ⟨4693002,4913388⟩,
  ⟨4692492,4912898⟩,
  ⟨4691982,4912409⟩,
  ⟨4691473,4911921⟩,
  ⟨4690964,4911433⟩,
  ⟨4690456,4910945⟩,
  ⟨4689949,4910458⟩,
  ⟨4689442,4909972⟩,
  ⟨4688936,4909486⟩,
  ⟨4688430,4909001⟩,
  ⟨4687925,4908517⟩,
  ⟨4687420,4908033⟩,
  ⟨4686917,4907549⟩,
  ⟨4686413,4907066⟩,
  ⟨4685910,4906584⟩,
  ⟨4685408,4906102⟩,
  ⟨4684906,4905621⟩,
  ⟨4684405,4905140⟩,
  ⟨4683905,4904660⟩,
  ⟨4683405,4904180⟩,
  ⟨4682905,4903701⟩,
  ⟨4682406,4903222⟩,
  ⟨4681908,4902744⟩,
  ⟨4681410,4902267⟩,
  ⟨4680913,4901790⟩,
  ⟨4680416,4901313⟩,
  ⟨4679920,4900837⟩,
  ⟨4679425,4900362⟩,
  ⟨4678930,4899887⟩,
  ⟨4678435,4899413⟩,
  ⟨4677941,4898939⟩,
  ⟨4677448,4898466⟩
]

theorem screenA247400Block00800_00832 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00800 screenA247400Boundary00832 screenA247400Rows00800_00832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 800 screenA247400Rows00800_00832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows00832_00864 : List CellEndpoint := [
  ⟨4676955,4897993⟩,
  ⟨4676463,4897521⟩,
  ⟨4675971,4897049⟩,
  ⟨4675480,4896578⟩,
  ⟨4674989,4896107⟩,
  ⟨4674499,4895637⟩,
  ⟨4674010,4895168⟩,
  ⟨4673521,4894699⟩,
  ⟨4673032,4894230⟩,
  ⟨4672544,4893762⟩,
  ⟨4672057,4893295⟩,
  ⟨4671570,4892827⟩,
  ⟨4671084,4892361⟩,
  ⟨4670598,4891895⟩,
  ⟨4670112,4891430⟩,
  ⟨4669628,4890965⟩,
  ⟨4669143,4890500⟩,
  ⟨4668660,4890036⟩,
  ⟨4668176,4889573⟩,
  ⟨4667694,4889110⟩,
  ⟨4667211,4888647⟩,
  ⟨4666730,4888185⟩,
  ⟨4666249,4887724⟩,
  ⟨4665768,4887263⟩,
  ⟨4665288,4886803⟩,
  ⟨4664808,4886343⟩,
  ⟨4664329,4885883⟩,
  ⟨4663851,4885424⟩,
  ⟨4663373,4884966⟩,
  ⟨4662895,4884508⟩,
  ⟨4662418,4884050⟩,
  ⟨4661941,4883593⟩
]

theorem screenA247400Block00832_00864 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00832 screenA247400Boundary00864 screenA247400Rows00832_00864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 832 screenA247400Rows00832_00864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows00864_00896 : List CellEndpoint := [
  ⟨4661465,4883137⟩,
  ⟨4660990,4882681⟩,
  ⟨4660515,4882225⟩,
  ⟨4660040,4881770⟩,
  ⟨4659566,4881316⟩,
  ⟨4659093,4880862⟩,
  ⟨4658620,4880408⟩,
  ⟨4658147,4879955⟩,
  ⟨4657675,4879502⟩,
  ⟨4657204,4879050⟩,
  ⟨4656733,4878598⟩,
  ⟨4656262,4878147⟩,
  ⟨4655792,4877697⟩,
  ⟨4655323,4877246⟩,
  ⟨4654853,4876797⟩,
  ⟨4654385,4876347⟩,
  ⟨4653917,4875899⟩,
  ⟨4653449,4875450⟩,
  ⟨4652982,4875002⟩,
  ⟨4652515,4874555⟩,
  ⟨4652049,4874108⟩,
  ⟨4651584,4873661⟩,
  ⟨4651119,4873215⟩,
  ⟨4650654,4872770⟩,
  ⟨4650190,4872325⟩,
  ⟨4649726,4871880⟩,
  ⟨4649263,4871436⟩,
  ⟨4648800,4870992⟩,
  ⟨4648338,4870549⟩,
  ⟨4647876,4870106⟩,
  ⟨4647414,4869664⟩,
  ⟨4646954,4869222⟩
]

theorem screenA247400Block00864_00896 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00864 screenA247400Boundary00896 screenA247400Rows00864_00896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 864 screenA247400Rows00864_00896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows00896_00928 : List CellEndpoint := [
  ⟨4646493,4868781⟩,
  ⟨4646033,4868340⟩,
  ⟨4645574,4867900⟩,
  ⟨4645115,4867459⟩,
  ⟨4644656,4867020⟩,
  ⟨4644198,4866581⟩,
  ⟨4643741,4866142⟩,
  ⟨4643283,4865704⟩,
  ⟨4642827,4865266⟩,
  ⟨4642371,4864829⟩,
  ⟨4641915,4864392⟩,
  ⟨4641459,4863955⟩,
  ⟨4641005,4863519⟩,
  ⟨4640550,4863084⟩,
  ⟨4640096,4862649⟩,
  ⟨4639643,4862214⟩,
  ⟨4639190,4861780⟩,
  ⟨4638737,4861346⟩,
  ⟨4638285,4860913⟩,
  ⟨4637834,4860480⟩,
  ⟨4637383,4860047⟩,
  ⟨4636932,4859615⟩,
  ⟨4636482,4859184⟩,
  ⟨4636032,4858753⟩,
  ⟨4635582,4858322⟩,
  ⟨4635133,4857892⟩,
  ⟨4634685,4857462⟩,
  ⟨4634237,4857032⟩,
  ⟨4633789,4856603⟩,
  ⟨4633342,4856175⟩,
  ⟨4632895,4855747⟩,
  ⟨4632449,4855319⟩
]

theorem screenA247400Block00896_00928 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00896 screenA247400Boundary00928 screenA247400Rows00896_00928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 896 screenA247400Rows00896_00928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows00928_00960 : List CellEndpoint := [
  ⟨4632003,4854892⟩,
  ⟨4631558,4854465⟩,
  ⟨4631113,4854038⟩,
  ⟨4630669,4853612⟩,
  ⟨4630224,4853187⟩,
  ⟨4629781,4852761⟩,
  ⟨4629338,4852337⟩,
  ⟨4628895,4851912⟩,
  ⟨4628453,4851488⟩,
  ⟨4628011,4851065⟩,
  ⟨4627569,4850642⟩,
  ⟨4627128,4850219⟩,
  ⟨4626688,4849797⟩,
  ⟨4626247,4849375⟩,
  ⟨4625808,4848954⟩,
  ⟨4625368,4848533⟩,
  ⟨4624929,4848112⟩,
  ⟨4624491,4847692⟩,
  ⟨4624053,4847272⟩,
  ⟨4623615,4846853⟩,
  ⟨4623178,4846434⟩,
  ⟨4622741,4846015⟩,
  ⟨4622305,4845597⟩,
  ⟨4621869,4845179⟩,
  ⟨4621434,4844762⟩,
  ⟨4620998,4844345⟩,
  ⟨4620564,4843929⟩,
  ⟨4620130,4843512⟩,
  ⟨4619696,4843097⟩,
  ⟨4619262,4842681⟩,
  ⟨4618829,4842267⟩,
  ⟨4618397,4841852⟩
]

theorem screenA247400Block00928_00960 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00928 screenA247400Boundary00960 screenA247400Rows00928_00960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 928 screenA247400Rows00928_00960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows00960_00992 : List CellEndpoint := [
  ⟨4617964,4841438⟩,
  ⟨4617533,4841024⟩,
  ⟨4617101,4840611⟩,
  ⟨4616670,4840198⟩,
  ⟨4616240,4839785⟩,
  ⟨4615810,4839373⟩,
  ⟨4615380,4838962⟩,
  ⟨4614951,4838550⟩,
  ⟨4614522,4838139⟩,
  ⟨4614093,4837729⟩,
  ⟨4613665,4837319⟩,
  ⟨4613238,4836909⟩,
  ⟨4612810,4836499⟩,
  ⟨4612383,4836090⟩,
  ⟨4611957,4835682⟩,
  ⟨4611531,4835274⟩,
  ⟨4611105,4834866⟩,
  ⟨4610680,4834458⟩,
  ⟨4610255,4834051⟩,
  ⟨4609830,4833645⟩,
  ⟨4609406,4833238⟩,
  ⟨4608983,4832832⟩,
  ⟨4608559,4832427⟩,
  ⟨4608136,4832022⟩,
  ⟨4607714,4831617⟩,
  ⟨4607292,4831212⟩,
  ⟨4606870,4830808⟩,
  ⟨4606449,4830405⟩,
  ⟨4606028,4830002⟩,
  ⟨4605607,4829599⟩,
  ⟨4605187,4829196⟩,
  ⟨4604767,4828794⟩
]

theorem screenA247400Block00960_00992 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00960 screenA247400Boundary00992 screenA247400Rows00960_00992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 960 screenA247400Rows00960_00992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows00992_01024 : List CellEndpoint := [
  ⟨4604348,4828392⟩,
  ⟨4603929,4827991⟩,
  ⟨4603510,4827590⟩,
  ⟨4603092,4827189⟩,
  ⟨4602674,4826789⟩,
  ⟨4602257,4826389⟩,
  ⟨4601840,4825990⟩,
  ⟨4601423,4825590⟩,
  ⟨4601007,4825192⟩,
  ⟨4600591,4824793⟩,
  ⟨4600175,4824395⟩,
  ⟨4599760,4823998⟩,
  ⟨4599345,4823600⟩,
  ⟨4598931,4823203⟩,
  ⟨4598517,4822807⟩,
  ⟨4598103,4822410⟩,
  ⟨4597690,4822015⟩,
  ⟨4597277,4821619⟩,
  ⟨4596864,4821224⟩,
  ⟨4596452,4820829⟩,
  ⟨4596040,4820435⟩,
  ⟨4595629,4820041⟩,
  ⟨4595218,4819647⟩,
  ⟨4594807,4819254⟩,
  ⟨4594397,4818861⟩,
  ⟨4593987,4818468⟩,
  ⟨4593578,4818076⟩,
  ⟨4593168,4817684⟩,
  ⟨4592760,4817292⟩,
  ⟨4592351,4816901⟩,
  ⟨4591943,4816510⟩,
  ⟨4591535,4816120⟩
]

theorem screenA247400Block00992_01024 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00992 screenA247400Boundary01024 screenA247400Rows00992_01024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 992 screenA247400Rows00992_01024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows00512_00576 : List CellEndpoint := screenA247400Rows00512_00544++screenA247400Rows00544_00576
theorem screenA247400Block00512_00576 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00512 screenA247400Boundary00576 screenA247400Rows00512_00576 :=
  screenA247400Block00512_00544.append screenA247400Block00544_00576

def screenA247400Rows00576_00640 : List CellEndpoint := screenA247400Rows00576_00608++screenA247400Rows00608_00640
theorem screenA247400Block00576_00640 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00576 screenA247400Boundary00640 screenA247400Rows00576_00640 :=
  screenA247400Block00576_00608.append screenA247400Block00608_00640

def screenA247400Rows00512_00640 : List CellEndpoint := screenA247400Rows00512_00576++screenA247400Rows00576_00640
theorem screenA247400Block00512_00640 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00512 screenA247400Boundary00640 screenA247400Rows00512_00640 :=
  screenA247400Block00512_00576.append screenA247400Block00576_00640

def screenA247400Rows00640_00704 : List CellEndpoint := screenA247400Rows00640_00672++screenA247400Rows00672_00704
theorem screenA247400Block00640_00704 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00640 screenA247400Boundary00704 screenA247400Rows00640_00704 :=
  screenA247400Block00640_00672.append screenA247400Block00672_00704

def screenA247400Rows00704_00768 : List CellEndpoint := screenA247400Rows00704_00736++screenA247400Rows00736_00768
theorem screenA247400Block00704_00768 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00704 screenA247400Boundary00768 screenA247400Rows00704_00768 :=
  screenA247400Block00704_00736.append screenA247400Block00736_00768

def screenA247400Rows00640_00768 : List CellEndpoint := screenA247400Rows00640_00704++screenA247400Rows00704_00768
theorem screenA247400Block00640_00768 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00640 screenA247400Boundary00768 screenA247400Rows00640_00768 :=
  screenA247400Block00640_00704.append screenA247400Block00704_00768

def screenA247400Rows00512_00768 : List CellEndpoint := screenA247400Rows00512_00640++screenA247400Rows00640_00768
theorem screenA247400Block00512_00768 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00512 screenA247400Boundary00768 screenA247400Rows00512_00768 :=
  screenA247400Block00512_00640.append screenA247400Block00640_00768

def screenA247400Rows00768_00832 : List CellEndpoint := screenA247400Rows00768_00800++screenA247400Rows00800_00832
theorem screenA247400Block00768_00832 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00768 screenA247400Boundary00832 screenA247400Rows00768_00832 :=
  screenA247400Block00768_00800.append screenA247400Block00800_00832

def screenA247400Rows00832_00896 : List CellEndpoint := screenA247400Rows00832_00864++screenA247400Rows00864_00896
theorem screenA247400Block00832_00896 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00832 screenA247400Boundary00896 screenA247400Rows00832_00896 :=
  screenA247400Block00832_00864.append screenA247400Block00864_00896

def screenA247400Rows00768_00896 : List CellEndpoint := screenA247400Rows00768_00832++screenA247400Rows00832_00896
theorem screenA247400Block00768_00896 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00768 screenA247400Boundary00896 screenA247400Rows00768_00896 :=
  screenA247400Block00768_00832.append screenA247400Block00832_00896

def screenA247400Rows00896_00960 : List CellEndpoint := screenA247400Rows00896_00928++screenA247400Rows00928_00960
theorem screenA247400Block00896_00960 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00896 screenA247400Boundary00960 screenA247400Rows00896_00960 :=
  screenA247400Block00896_00928.append screenA247400Block00928_00960

def screenA247400Rows00960_01024 : List CellEndpoint := screenA247400Rows00960_00992++screenA247400Rows00992_01024
theorem screenA247400Block00960_01024 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00960 screenA247400Boundary01024 screenA247400Rows00960_01024 :=
  screenA247400Block00960_00992.append screenA247400Block00992_01024

def screenA247400Rows00896_01024 : List CellEndpoint := screenA247400Rows00896_00960++screenA247400Rows00960_01024
theorem screenA247400Block00896_01024 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00896 screenA247400Boundary01024 screenA247400Rows00896_01024 :=
  screenA247400Block00896_00960.append screenA247400Block00960_01024

def screenA247400Rows00768_01024 : List CellEndpoint := screenA247400Rows00768_00896++screenA247400Rows00896_01024
theorem screenA247400Block00768_01024 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00768 screenA247400Boundary01024 screenA247400Rows00768_01024 :=
  screenA247400Block00768_00896.append screenA247400Block00896_01024

def screenA247400Rows00512_01024 : List CellEndpoint := screenA247400Rows00512_00768++screenA247400Rows00768_01024
theorem screenA247400Block00512_01024 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00512 screenA247400Boundary01024 screenA247400Rows00512_01024 :=
  screenA247400Block00512_00768.append screenA247400Block00768_01024

end V8.RealModel.ScreenGrid
