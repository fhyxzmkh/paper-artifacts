import V8Math.ScreenB577900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB577900Rows01024_01056 : List CellEndpoint := [
  ⟨4774801,4991722⟩,
  ⟨4774409,4991345⟩,
  ⟨4774017,4990968⟩,
  ⟨4773625,4990592⟩,
  ⟨4773233,4990216⟩,
  ⟨4772842,4989840⟩,
  ⟨4772452,4989465⟩,
  ⟨4772061,4989090⟩,
  ⟨4771671,4988715⟩,
  ⟨4771281,4988341⟩,
  ⟨4770892,4987967⟩,
  ⟨4770503,4987594⟩,
  ⟨4770114,4987220⟩,
  ⟨4769726,4986847⟩,
  ⟨4769338,4986475⟩,
  ⟨4768950,4986102⟩,
  ⟨4768563,4985730⟩,
  ⟨4768176,4985359⟩,
  ⟨4767790,4984988⟩,
  ⟨4767403,4984617⟩,
  ⟨4767017,4984246⟩,
  ⟨4766632,4983876⟩,
  ⟨4766247,4983506⟩,
  ⟨4765862,4983136⟩,
  ⟨4765477,4982767⟩,
  ⟨4765093,4982398⟩,
  ⟨4764709,4982029⟩,
  ⟨4764326,4981661⟩,
  ⟨4763942,4981293⟩,
  ⟨4763559,4980925⟩,
  ⟨4763177,4980558⟩,
  ⟨4762795,4980191⟩
]

theorem screenB577900Block01024_01056 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01024 screenB577900Boundary01056 screenB577900Rows01024_01056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 1024 screenB577900Rows01024_01056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows01056_01088 : List CellEndpoint := [
  ⟨4762413,4979824⟩,
  ⟨4762031,4979458⟩,
  ⟨4761650,4979092⟩,
  ⟨4761269,4978726⟩,
  ⟨4760889,4978361⟩,
  ⟨4760508,4977995⟩,
  ⟨4760128,4977631⟩,
  ⟨4759749,4977266⟩,
  ⟨4759370,4976902⟩,
  ⟨4758991,4976538⟩,
  ⟨4758612,4976175⟩,
  ⟨4758234,4975811⟩,
  ⟨4757856,4975449⟩,
  ⟨4757478,4975086⟩,
  ⟨4757101,4974724⟩,
  ⟨4756724,4974362⟩,
  ⟨4756348,4974000⟩,
  ⟨4755971,4973639⟩,
  ⟨4755595,4973278⟩,
  ⟨4755220,4972917⟩,
  ⟨4754844,4972557⟩,
  ⟨4754469,4972197⟩,
  ⟨4754095,4971837⟩,
  ⟨4753720,4971478⟩,
  ⟨4753346,4971118⟩,
  ⟨4752972,4970760⟩,
  ⟨4752599,4970401⟩,
  ⟨4752226,4970043⟩,
  ⟨4751853,4969685⟩,
  ⟨4751481,4969327⟩,
  ⟨4751109,4968970⟩,
  ⟨4750737,4968613⟩
]

theorem screenB577900Block01056_01088 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01056 screenB577900Boundary01088 screenB577900Rows01056_01088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 1056 screenB577900Rows01056_01088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows01088_01120 : List CellEndpoint := [
  ⟨4750365,4968256⟩,
  ⟨4749994,4967900⟩,
  ⟨4749623,4967544⟩,
  ⟨4749252,4967188⟩,
  ⟨4748882,4966833⟩,
  ⟨4748512,4966477⟩,
  ⟨4748143,4966123⟩,
  ⟨4747773,4965768⟩,
  ⟨4747404,4965414⟩,
  ⟨4747036,4965060⟩,
  ⟨4746667,4964706⟩,
  ⟨4746299,4964353⟩,
  ⟨4745931,4964000⟩,
  ⟨4745564,4963647⟩,
  ⟨4745197,4963294⟩,
  ⟨4744830,4962942⟩,
  ⟨4744463,4962590⟩,
  ⟨4744097,4962239⟩,
  ⟨4743731,4961887⟩,
  ⟨4743365,4961536⟩,
  ⟨4743000,4961186⟩,
  ⟨4742635,4960835⟩,
  ⟨4742270,4960485⟩,
  ⟨4741906,4960135⟩,
  ⟨4741542,4959786⟩,
  ⟨4741178,4959436⟩,
  ⟨4740814,4959088⟩,
  ⟨4740451,4958739⟩,
  ⟨4740088,4958390⟩,
  ⟨4739725,4958042⟩,
  ⟨4739363,4957695⟩,
  ⟨4739001,4957347⟩
]

theorem screenB577900Block01088_01120 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01088 screenB577900Boundary01120 screenB577900Rows01088_01120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 1088 screenB577900Rows01088_01120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows01120_01152 : List CellEndpoint := [
  ⟨4738639,4957000⟩,
  ⟨4738278,4956653⟩,
  ⟨4737917,4956306⟩,
  ⟨4737556,4955960⟩,
  ⟨4737195,4955614⟩,
  ⟨4736835,4955268⟩,
  ⟨4736475,4954922⟩,
  ⟨4736115,4954577⟩,
  ⟨4735756,4954232⟩,
  ⟨4735397,4953888⟩,
  ⟨4735038,4953543⟩,
  ⟨4734680,4953199⟩,
  ⟨4734321,4952855⟩,
  ⟨4733964,4952512⟩,
  ⟨4733606,4952169⟩,
  ⟨4733249,4951826⟩,
  ⟨4732891,4951483⟩,
  ⟨4732535,4951141⟩,
  ⟨4732178,4950798⟩,
  ⟨4731822,4950457⟩,
  ⟨4731466,4950115⟩,
  ⟨4731111,4949774⟩,
  ⟨4730755,4949433⟩,
  ⟨4730400,4949092⟩,
  ⟨4730045,4948751⟩,
  ⟨4729691,4948411⟩,
  ⟨4729337,4948071⟩,
  ⟨4728983,4947732⟩,
  ⟨4728629,4947392⟩,
  ⟨4728276,4947053⟩,
  ⟨4727923,4946714⟩,
  ⟨4727570,4946376⟩
]

theorem screenB577900Block01120_01152 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01120 screenB577900Boundary01152 screenB577900Rows01120_01152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 1120 screenB577900Rows01120_01152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows01152_01184 : List CellEndpoint := [
  ⟨4727218,4946038⟩,
  ⟨4726865,4945700⟩,
  ⟨4726514,4945362⟩,
  ⟨4726162,4945024⟩,
  ⟨4725811,4944687⟩,
  ⟨4725459,4944350⟩,
  ⟨4725109,4944014⟩,
  ⟨4724758,4943677⟩,
  ⟨4724408,4943341⟩,
  ⟨4724058,4943005⟩,
  ⟨4723708,4942670⟩,
  ⟨4723359,4942334⟩,
  ⟨4723010,4941999⟩,
  ⟨4722661,4941665⟩,
  ⟨4722312,4941330⟩,
  ⟨4721964,4940996⟩,
  ⟨4721616,4940662⟩,
  ⟨4721268,4940328⟩,
  ⟨4720921,4939995⟩,
  ⟨4720573,4939662⟩,
  ⟨4720226,4939329⟩,
  ⟨4719880,4938996⟩,
  ⟨4719533,4938664⟩,
  ⟨4719187,4938331⟩,
  ⟨4718841,4938000⟩,
  ⟨4718496,4937668⟩,
  ⟨4718150,4937337⟩,
  ⟨4717805,4937006⟩,
  ⟨4717461,4936675⟩,
  ⟨4717116,4936344⟩,
  ⟨4716772,4936014⟩,
  ⟨4716428,4935684⟩
]

theorem screenB577900Block01152_01184 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01152 screenB577900Boundary01184 screenB577900Rows01152_01184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 1152 screenB577900Rows01152_01184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows01184_01216 : List CellEndpoint := [
  ⟨4716084,4935354⟩,
  ⟨4715741,4935024⟩,
  ⟨4715398,4934695⟩,
  ⟨4715055,4934366⟩,
  ⟨4714712,4934037⟩,
  ⟨4714370,4933709⟩,
  ⟨4714028,4933381⟩,
  ⟨4713686,4933053⟩,
  ⟨4713344,4932725⟩,
  ⟨4713003,4932397⟩,
  ⟨4712662,4932070⟩,
  ⟨4712321,4931743⟩,
  ⟨4711980,4931416⟩,
  ⟨4711640,4931090⟩,
  ⟨4711300,4930764⟩,
  ⟨4710960,4930438⟩,
  ⟨4710621,4930112⟩,
  ⟨4710282,4929787⟩,
  ⟨4709943,4929461⟩,
  ⟨4709604,4929136⟩,
  ⟨4709265,4928812⟩,
  ⟨4708927,4928487⟩,
  ⟨4708589,4928163⟩,
  ⟨4708252,4927839⟩,
  ⟨4707914,4927515⟩,
  ⟨4707577,4927192⟩,
  ⟨4707240,4926869⟩,
  ⟨4706903,4926546⟩,
  ⟨4706567,4926223⟩,
  ⟨4706231,4925901⟩,
  ⟨4705895,4925578⟩,
  ⟨4705559,4925256⟩
]

theorem screenB577900Block01184_01216 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01184 screenB577900Boundary01216 screenB577900Rows01184_01216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 1184 screenB577900Rows01184_01216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows01216_01248 : List CellEndpoint := [
  ⟨4705224,4924935⟩,
  ⟨4704889,4924613⟩,
  ⟨4704554,4924292⟩,
  ⟨4704219,4923971⟩,
  ⟨4703885,4923650⟩,
  ⟨4703551,4923330⟩,
  ⟨4703217,4923009⟩,
  ⟨4702883,4922689⟩,
  ⟨4702550,4922369⟩,
  ⟨4702217,4922050⟩,
  ⟨4701884,4921731⟩,
  ⟨4701551,4921411⟩,
  ⟨4701219,4921093⟩,
  ⟨4700887,4920774⟩,
  ⟨4700555,4920456⟩,
  ⟨4700223,4920138⟩,
  ⟨4699892,4919820⟩,
  ⟨4699561,4919502⟩,
  ⟨4699230,4919185⟩,
  ⟨4698899,4918868⟩,
  ⟨4698569,4918551⟩,
  ⟨4698239,4918234⟩,
  ⟨4697909,4917918⟩,
  ⟨4697579,4917601⟩,
  ⟨4697250,4917285⟩,
  ⟨4696921,4916970⟩,
  ⟨4696592,4916654⟩,
  ⟨4696263,4916339⟩,
  ⟨4695935,4916024⟩,
  ⟨4695606,4915709⟩,
  ⟨4695279,4915394⟩,
  ⟨4694951,4915080⟩
]

theorem screenB577900Block01216_01248 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01216 screenB577900Boundary01248 screenB577900Rows01216_01248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 1216 screenB577900Rows01216_01248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows01248_01280 : List CellEndpoint := [
  ⟨4694623,4914766⟩,
  ⟨4694296,4914452⟩,
  ⟨4693969,4914139⟩,
  ⟨4693642,4913825⟩,
  ⟨4693316,4913512⟩,
  ⟨4692990,4913199⟩,
  ⟨4692664,4912886⟩,
  ⟨4692338,4912574⟩,
  ⟨4692012,4912262⟩,
  ⟨4691687,4911950⟩,
  ⟨4691362,4911638⟩,
  ⟨4691037,4911326⟩,
  ⟨4690712,4911015⟩,
  ⟨4690388,4910704⟩,
  ⟨4690064,4910393⟩,
  ⟨4689740,4910082⟩,
  ⟨4689416,4909772⟩,
  ⟨4689093,4909462⟩,
  ⟨4688770,4909152⟩,
  ⟨4688447,4908842⟩,
  ⟨4688124,4908533⟩,
  ⟨4687802,4908223⟩,
  ⟨4687479,4907914⟩,
  ⟨4687157,4907605⟩,
  ⟨4686835,4907297⟩,
  ⟨4686514,4906989⟩,
  ⟨4686193,4906680⟩,
  ⟨4685872,4906372⟩,
  ⟨4685551,4906065⟩,
  ⟨4685230,4905757⟩,
  ⟨4684910,4905450⟩,
  ⟨4684589,4905143⟩
]

theorem screenB577900Block01248_01280 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01248 screenB577900Boundary01280 screenB577900Rows01248_01280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 1248 screenB577900Rows01248_01280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows01280_01312 : List CellEndpoint := [
  ⟨4684270,4904836⟩,
  ⟨4683950,4904530⟩,
  ⟨4683630,4904223⟩,
  ⟨4683311,4903917⟩,
  ⟨4682992,4903611⟩,
  ⟨4682673,4903305⟩,
  ⟨4682355,4903000⟩,
  ⟨4682036,4902695⟩,
  ⟨4681718,4902390⟩,
  ⟨4681400,4902085⟩,
  ⟨4681083,4901780⟩,
  ⟨4680765,4901476⟩,
  ⟨4680448,4901172⟩,
  ⟨4680131,4900868⟩,
  ⟨4679814,4900564⟩,
  ⟨4679498,4900260⟩,
  ⟨4679181,4899957⟩,
  ⟨4678865,4899654⟩,
  ⟨4678549,4899351⟩,
  ⟨4678234,4899048⟩,
  ⟨4677918,4898746⟩,
  ⟨4677603,4898444⟩,
  ⟨4677288,4898142⟩,
  ⟨4676974,4897840⟩,
  ⟨4676659,4897538⟩,
  ⟨4676345,4897237⟩,
  ⟨4676031,4896936⟩,
  ⟨4675717,4896635⟩,
  ⟨4675403,4896334⟩,
  ⟨4675090,4896034⟩,
  ⟨4674776,4895733⟩,
  ⟨4674463,4895433⟩
]

theorem screenB577900Block01280_01312 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01280 screenB577900Boundary01312 screenB577900Rows01280_01312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 1280 screenB577900Rows01280_01312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows01312_01344 : List CellEndpoint := [
  ⟨4674151,4895133⟩,
  ⟨4673838,4894834⟩,
  ⟨4673526,4894534⟩,
  ⟨4673214,4894235⟩,
  ⟨4672902,4893936⟩,
  ⟨4672590,4893637⟩,
  ⟨4672279,4893339⟩,
  ⟨4671967,4893040⟩,
  ⟨4671656,4892742⟩,
  ⟨4671346,4892444⟩,
  ⟨4671035,4892146⟩,
  ⟨4670725,4891849⟩,
  ⟨4670415,4891551⟩,
  ⟨4670105,4891254⟩,
  ⟨4669795,4890957⟩,
  ⟨4669485,4890660⟩,
  ⟨4669176,4890364⟩,
  ⟨4668867,4890068⟩,
  ⟨4668558,4889771⟩,
  ⟨4668249,4889475⟩,
  ⟨4667941,4889180⟩,
  ⟨4667633,4888884⟩,
  ⟨4667325,4888589⟩,
  ⟨4667017,4888294⟩,
  ⟨4666709,4887999⟩,
  ⟨4666402,4887704⟩,
  ⟨4666095,4887410⟩,
  ⟨4665788,4887116⟩,
  ⟨4665481,4886821⟩,
  ⟨4665174,4886528⟩,
  ⟨4664868,4886234⟩,
  ⟨4664562,4885940⟩
]

theorem screenB577900Block01312_01344 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01312 screenB577900Boundary01344 screenB577900Rows01312_01344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 1312 screenB577900Rows01312_01344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows01344_01376 : List CellEndpoint := [
  ⟨4664256,4885647⟩,
  ⟨4663950,4885354⟩,
  ⟨4663645,4885061⟩,
  ⟨4663340,4884769⟩,
  ⟨4663034,4884476⟩,
  ⟨4662730,4884184⟩,
  ⟨4662425,4883892⟩,
  ⟨4662120,4883600⟩,
  ⟨4661816,4883308⟩,
  ⟨4661512,4883017⟩,
  ⟨4661208,4882726⟩,
  ⟨4660905,4882435⟩,
  ⟨4660601,4882144⟩,
  ⟨4660298,4881853⟩,
  ⟨4659995,4881563⟩,
  ⟨4659692,4881272⟩,
  ⟨4659390,4880982⟩,
  ⟨4659087,4880692⟩,
  ⟨4658785,4880403⟩,
  ⟨4658483,4880113⟩,
  ⟨4658181,4879824⟩,
  ⟨4657880,4879535⟩,
  ⟨4657578,4879246⟩,
  ⟨4657277,4878957⟩,
  ⟨4656976,4878669⟩,
  ⟨4656675,4878380⟩,
  ⟨4656375,4878092⟩,
  ⟨4656074,4877804⟩,
  ⟨4655774,4877517⟩,
  ⟨4655474,4877229⟩,
  ⟨4655174,4876942⟩,
  ⟨4654875,4876655⟩
]

theorem screenB577900Block01344_01376 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01344 screenB577900Boundary01376 screenB577900Rows01344_01376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 1344 screenB577900Rows01344_01376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows01376_01408 : List CellEndpoint := [
  ⟨4654575,4876368⟩,
  ⟨4654276,4876081⟩,
  ⟨4653977,4875794⟩,
  ⟨4653678,4875508⟩,
  ⟨4653380,4875222⟩,
  ⟨4653081,4874936⟩,
  ⟨4652783,4874650⟩,
  ⟨4652485,4874364⟩,
  ⟨4652187,4874079⟩,
  ⟨4651890,4873794⟩,
  ⟨4651592,4873509⟩,
  ⟨4651295,4873224⟩,
  ⟨4650998,4872939⟩,
  ⟨4650701,4872655⟩,
  ⟨4650405,4872370⟩,
  ⟨4650108,4872086⟩,
  ⟨4649812,4871802⟩,
  ⟨4649516,4871519⟩,
  ⟨4649220,4871235⟩,
  ⟨4648925,4870952⟩,
  ⟨4648629,4870669⟩,
  ⟨4648334,4870386⟩,
  ⟨4648039,4870103⟩,
  ⟨4647744,4869820⟩,
  ⟨4647449,4869538⟩,
  ⟨4647155,4869256⟩,
  ⟨4646861,4868974⟩,
  ⟨4646567,4868692⟩,
  ⟨4646273,4868410⟩,
  ⟨4645979,4868129⟩,
  ⟨4645685,4867848⟩,
  ⟨4645392,4867566⟩
]

theorem screenB577900Block01376_01408 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01376 screenB577900Boundary01408 screenB577900Rows01376_01408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 1376 screenB577900Rows01376_01408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows01408_01440 : List CellEndpoint := [
  ⟨4645099,4867286⟩,
  ⟨4644806,4867005⟩,
  ⟨4644513,4866724⟩,
  ⟨4644221,4866444⟩,
  ⟨4643928,4866164⟩,
  ⟨4643636,4865884⟩,
  ⟨4643344,4865604⟩,
  ⟨4643052,4865324⟩,
  ⟨4642761,4865045⟩,
  ⟨4642469,4864766⟩,
  ⟨4642178,4864487⟩,
  ⟨4641887,4864208⟩,
  ⟨4641596,4863929⟩,
  ⟨4641306,4863650⟩,
  ⟨4641015,4863372⟩,
  ⟨4640725,4863094⟩,
  ⟨4640435,4862816⟩,
  ⟨4640145,4862538⟩,
  ⟨4639855,4862260⟩,
  ⟨4639565,4861983⟩,
  ⟨4639276,4861706⟩,
  ⟨4638987,4861429⟩,
  ⟨4638698,4861152⟩,
  ⟨4638409,4860875⟩,
  ⟨4638120,4860598⟩,
  ⟨4637832,4860322⟩,
  ⟨4637544,4860046⟩,
  ⟨4637256,4859770⟩,
  ⟨4636968,4859494⟩,
  ⟨4636680,4859218⟩,
  ⟨4636393,4858943⟩,
  ⟨4636105,4858667⟩
]

theorem screenB577900Block01408_01440 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01408 screenB577900Boundary01440 screenB577900Rows01408_01440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 1408 screenB577900Rows01408_01440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows01440_01472 : List CellEndpoint := [
  ⟨4635818,4858392⟩,
  ⟨4635531,4858117⟩,
  ⟨4635244,4857843⟩,
  ⟨4634958,4857568⟩,
  ⟨4634671,4857294⟩,
  ⟨4634385,4857019⟩,
  ⟨4634099,4856745⟩,
  ⟨4633813,4856471⟩,
  ⟨4633527,4856198⟩,
  ⟨4633242,4855924⟩,
  ⟨4632957,4855651⟩,
  ⟨4632672,4855377⟩,
  ⟨4632387,4855104⟩,
  ⟨4632102,4854832⟩,
  ⟨4631817,4854559⟩,
  ⟨4631533,4854286⟩,
  ⟨4631248,4854014⟩,
  ⟨4630964,4853742⟩,
  ⟨4630680,4853470⟩,
  ⟨4630397,4853198⟩,
  ⟨4630113,4852926⟩,
  ⟨4629830,4852655⟩,
  ⟨4629547,4852384⟩,
  ⟨4629264,4852112⟩,
  ⟨4628981,4851842⟩,
  ⟨4628698,4851571⟩,
  ⟨4628416,4851300⟩,
  ⟨4628133,4851030⟩,
  ⟨4627851,4850759⟩,
  ⟨4627569,4850489⟩,
  ⟨4627288,4850219⟩,
  ⟨4627006,4849950⟩
]

theorem screenB577900Block01440_01472 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01440 screenB577900Boundary01472 screenB577900Rows01440_01472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 1440 screenB577900Rows01440_01472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows01472_01504 : List CellEndpoint := [
  ⟨4626725,4849680⟩,
  ⟨4626443,4849410⟩,
  ⟨4626162,4849141⟩,
  ⟨4625881,4848872⟩,
  ⟨4625601,4848603⟩,
  ⟨4625320,4848334⟩,
  ⟨4625040,4848066⟩,
  ⟨4624760,4847797⟩,
  ⟨4624479,4847529⟩,
  ⟨4624200,4847261⟩,
  ⟨4623920,4846993⟩,
  ⟨4623640,4846725⟩,
  ⟨4623361,4846458⟩,
  ⟨4623082,4846190⟩,
  ⟨4622803,4845923⟩,
  ⟨4622524,4845656⟩,
  ⟨4622246,4845389⟩,
  ⟨4621967,4845122⟩,
  ⟨4621689,4844856⟩,
  ⟨4621411,4844589⟩,
  ⟨4621133,4844323⟩,
  ⟨4620855,4844057⟩,
  ⟨4620577,4843791⟩,
  ⟨4620300,4843525⟩,
  ⟨4620023,4843260⟩,
  ⟨4619745,4842994⟩,
  ⟨4619468,4842729⟩,
  ⟨4619192,4842464⟩,
  ⟨4618915,4842199⟩,
  ⟨4618639,4841934⟩,
  ⟨4618362,4841670⟩,
  ⟨4618086,4841405⟩
]

theorem screenB577900Block01472_01504 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01472 screenB577900Boundary01504 screenB577900Rows01472_01504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 1472 screenB577900Rows01472_01504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows01504_01536 : List CellEndpoint := [
  ⟨4617810,4841141⟩,
  ⟨4617535,4840877⟩,
  ⟨4617259,4840613⟩,
  ⟨4616984,4840349⟩,
  ⟨4616708,4840085⟩,
  ⟨4616433,4839822⟩,
  ⟨4616158,4839558⟩,
  ⟨4615884,4839295⟩,
  ⟨4615609,4839032⟩,
  ⟨4615335,4838769⟩,
  ⟨4615060,4838507⟩,
  ⟨4614786,4838244⟩,
  ⟨4614512,4837982⟩,
  ⟨4614239,4837720⟩,
  ⟨4613965,4837458⟩,
  ⟨4613692,4837196⟩,
  ⟨4613418,4836934⟩,
  ⟨4613145,4836672⟩,
  ⟨4612872,4836411⟩,
  ⟨4612600,4836150⟩,
  ⟨4612327,4835889⟩,
  ⟨4612054,4835628⟩,
  ⟨4611782,4835367⟩,
  ⟨4611510,4835106⟩,
  ⟨4611238,4834846⟩,
  ⟨4610966,4834586⟩,
  ⟨4610695,4834325⟩,
  ⟨4610423,4834065⟩,
  ⟨4610152,4833806⟩,
  ⟨4609881,4833546⟩,
  ⟨4609610,4833286⟩,
  ⟨4609339,4833027⟩
]

theorem screenB577900Block01504_01536 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01504 screenB577900Boundary01536 screenB577900Rows01504_01536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 1504 screenB577900Rows01504_01536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows01536_01568 : List CellEndpoint := [
  ⟨4609068,4832768⟩,
  ⟨4608798,4832509⟩,
  ⟨4608528,4832250⟩,
  ⟨4608257,4831991⟩,
  ⟨4607987,4831733⟩,
  ⟨4607718,4831474⟩,
  ⟨4607448,4831216⟩,
  ⟨4607178,4830958⟩,
  ⟨4606909,4830700⟩,
  ⟨4606640,4830442⟩,
  ⟨4606371,4830184⟩,
  ⟨4606102,4829927⟩,
  ⟨4605833,4829670⟩,
  ⟨4605565,4829412⟩,
  ⟨4605296,4829155⟩,
  ⟨4605028,4828898⟩,
  ⟨4604760,4828642⟩,
  ⟨4604492,4828385⟩,
  ⟨4604224,4828129⟩,
  ⟨4603956,4827872⟩,
  ⟨4603689,4827616⟩,
  ⟨4603422,4827360⟩,
  ⟨4603155,4827104⟩,
  ⟨4602888,4826849⟩,
  ⟨4602621,4826593⟩,
  ⟨4602354,4826338⟩,
  ⟨4602088,4826083⟩,
  ⟨4601821,4825828⟩,
  ⟨4601555,4825573⟩,
  ⟨4601289,4825318⟩,
  ⟨4601023,4825063⟩,
  ⟨4600757,4824809⟩
]

theorem screenB577900Block01536_01568 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01536 screenB577900Boundary01568 screenB577900Rows01536_01568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 1536 screenB577900Rows01536_01568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows01568_01600 : List CellEndpoint := [
  ⟨4600492,4824555⟩,
  ⟨4600226,4824300⟩,
  ⟨4599961,4824046⟩,
  ⟨4599696,4823793⟩,
  ⟨4599431,4823539⟩,
  ⟨4599166,4823285⟩,
  ⟨4598901,4823032⟩,
  ⟨4598637,4822779⟩,
  ⟨4598373,4822525⟩,
  ⟨4598108,4822272⟩,
  ⟨4597844,4822020⟩,
  ⟨4597580,4821767⟩,
  ⟨4597317,4821514⟩,
  ⟨4597053,4821262⟩,
  ⟨4596790,4821010⟩,
  ⟨4596526,4820758⟩,
  ⟨4596263,4820506⟩,
  ⟨4596000,4820254⟩,
  ⟨4595737,4820002⟩,
  ⟨4595475,4819751⟩,
  ⟨4595212,4819499⟩,
  ⟨4594950,4819248⟩,
  ⟨4594688,4818997⟩,
  ⟨4594426,4818746⟩,
  ⟨4594164,4818496⟩,
  ⟨4593902,4818245⟩,
  ⟨4593640,4817994⟩,
  ⟨4593379,4817744⟩,
  ⟨4593118,4817494⟩,
  ⟨4592856,4817244⟩,
  ⟨4592595,4816994⟩,
  ⟨4592335,4816744⟩
]

theorem screenB577900Block01568_01600 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01568 screenB577900Boundary01600 screenB577900Rows01568_01600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 1568 screenB577900Rows01568_01600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows01600_01632 : List CellEndpoint := [
  ⟨4592074,4816495⟩,
  ⟨4591813,4816245⟩,
  ⟨4591553,4815996⟩,
  ⟨4591293,4815747⟩,
  ⟨4591032,4815498⟩,
  ⟨4590772,4815249⟩,
  ⟨4590513,4815000⟩,
  ⟨4590253,4814751⟩,
  ⟨4589993,4814503⟩,
  ⟨4589734,4814254⟩,
  ⟨4589475,4814006⟩,
  ⟨4589216,4813758⟩,
  ⟨4588957,4813510⟩,
  ⟨4588698,4813263⟩,
  ⟨4588439,4813015⟩,
  ⟨4588181,4812768⟩,
  ⟨4587923,4812520⟩,
  ⟨4587664,4812273⟩,
  ⟨4587406,4812026⟩,
  ⟨4587148,4811779⟩,
  ⟨4586891,4811532⟩,
  ⟨4586633,4811286⟩,
  ⟨4586376,4811039⟩,
  ⟨4586118,4810793⟩,
  ⟨4585861,4810547⟩,
  ⟨4585604,4810301⟩,
  ⟨4585347,4810055⟩,
  ⟨4585090,4809809⟩,
  ⟨4584834,4809563⟩,
  ⟨4584577,4809318⟩,
  ⟨4584321,4809072⟩,
  ⟨4584065,4808827⟩
]

theorem screenB577900Block01600_01632 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01600 screenB577900Boundary01632 screenB577900Rows01600_01632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 1600 screenB577900Rows01600_01632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows01632_01664 : List CellEndpoint := [
  ⟨4583809,4808582⟩,
  ⟨4583553,4808337⟩,
  ⟨4583297,4808092⟩,
  ⟨4583042,4807848⟩,
  ⟨4582786,4807603⟩,
  ⟨4582531,4807359⟩,
  ⟨4582276,4807114⟩,
  ⟨4582021,4806870⟩,
  ⟨4581766,4806626⟩,
  ⟨4581511,4806382⟩,
  ⟨4581256,4806139⟩,
  ⟨4581002,4805895⟩,
  ⟨4580748,4805652⟩,
  ⟨4580493,4805408⟩,
  ⟨4580239,4805165⟩,
  ⟨4579985,4804922⟩,
  ⟨4579732,4804679⟩,
  ⟨4579478,4804437⟩,
  ⟨4579225,4804194⟩,
  ⟨4578971,4803951⟩,
  ⟨4578718,4803709⟩,
  ⟨4578465,4803467⟩,
  ⟨4578212,4803225⟩,
  ⟨4577959,4802983⟩,
  ⟨4577707,4802741⟩,
  ⟨4577454,4802499⟩,
  ⟨4577202,4802258⟩,
  ⟨4576950,4802016⟩,
  ⟨4576698,4801775⟩,
  ⟨4576446,4801534⟩,
  ⟨4576194,4801293⟩,
  ⟨4575942,4801052⟩
]

theorem screenB577900Block01632_01664 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01632 screenB577900Boundary01664 screenB577900Rows01632_01664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 1632 screenB577900Rows01632_01664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows01664_01696 : List CellEndpoint := [
  ⟨4575691,4800811⟩,
  ⟨4575439,4800571⟩,
  ⟨4575188,4800330⟩,
  ⟨4574937,4800090⟩,
  ⟨4574686,4799850⟩,
  ⟨4574435,4799610⟩,
  ⟨4574184,4799370⟩,
  ⟨4573934,4799130⟩,
  ⟨4573683,4798890⟩,
  ⟨4573433,4798651⟩,
  ⟨4573183,4798411⟩,
  ⟨4572933,4798172⟩,
  ⟨4572683,4797933⟩,
  ⟨4572433,4797694⟩,
  ⟨4572184,4797455⟩,
  ⟨4571934,4797216⟩,
  ⟨4571685,4796978⟩,
  ⟨4571436,4796739⟩,
  ⟨4571187,4796501⟩,
  ⟨4570938,4796263⟩,
  ⟨4570689,4796024⟩,
  ⟨4570440,4795786⟩,
  ⟨4570192,4795549⟩,
  ⟨4569944,4795311⟩,
  ⟨4569695,4795073⟩,
  ⟨4569447,4794836⟩,
  ⟨4569199,4794599⟩,
  ⟨4568951,4794361⟩,
  ⟨4568704,4794124⟩,
  ⟨4568456,4793887⟩,
  ⟨4568209,4793651⟩,
  ⟨4567961,4793414⟩
]

theorem screenB577900Block01664_01696 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01664 screenB577900Boundary01696 screenB577900Rows01664_01696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 1664 screenB577900Rows01664_01696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows01696_01728 : List CellEndpoint := [
  ⟨4567714,4793177⟩,
  ⟨4567467,4792941⟩,
  ⟨4567220,4792705⟩,
  ⟨4566974,4792468⟩,
  ⟨4566727,4792232⟩,
  ⟨4566480,4791997⟩,
  ⟨4566234,4791761⟩,
  ⟨4565988,4791525⟩,
  ⟨4565742,4791290⟩,
  ⟨4565496,4791054⟩,
  ⟨4565250,4790819⟩,
  ⟨4565004,4790584⟩,
  ⟨4564759,4790349⟩,
  ⟨4564513,4790114⟩,
  ⟨4564268,4789879⟩,
  ⟨4564023,4789645⟩,
  ⟨4563778,4789410⟩,
  ⟨4563533,4789176⟩,
  ⟨4563288,4788941⟩,
  ⟨4563043,4788707⟩,
  ⟨4562799,4788473⟩,
  ⟨4562554,4788239⟩,
  ⟨4562310,4788006⟩,
  ⟨4562066,4787772⟩,
  ⟨4561822,4787539⟩,
  ⟨4561578,4787305⟩,
  ⟨4561334,4787072⟩,
  ⟨4561091,4786839⟩,
  ⟨4560847,4786606⟩,
  ⟨4560604,4786373⟩,
  ⟨4560360,4786140⟩,
  ⟨4560117,4785908⟩
]

theorem screenB577900Block01696_01728 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01696 screenB577900Boundary01728 screenB577900Rows01696_01728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 1696 screenB577900Rows01696_01728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows01728_01760 : List CellEndpoint := [
  ⟨4559874,4785675⟩,
  ⟨4559631,4785443⟩,
  ⟨4559389,4785210⟩,
  ⟨4559146,4784978⟩,
  ⟨4558904,4784746⟩,
  ⟨4558661,4784514⟩,
  ⟨4558419,4784283⟩,
  ⟨4558177,4784051⟩,
  ⟨4557935,4783820⟩,
  ⟨4557693,4783588⟩,
  ⟨4557452,4783357⟩,
  ⟨4557210,4783126⟩,
  ⟨4556969,4782895⟩,
  ⟨4556727,4782664⟩,
  ⟨4556486,4782433⟩,
  ⟨4556245,4782202⟩,
  ⟨4556004,4781972⟩,
  ⟨4555763,4781741⟩,
  ⟨4555523,4781511⟩,
  ⟨4555282,4781281⟩,
  ⟨4555042,4781051⟩,
  ⟨4554801,4780821⟩,
  ⟨4554561,4780591⟩,
  ⟨4554321,4780362⟩,
  ⟨4554081,4780132⟩,
  ⟨4553841,4779903⟩,
  ⟨4553602,4779673⟩,
  ⟨4553362,4779444⟩,
  ⟨4553123,4779215⟩,
  ⟨4552883,4778986⟩,
  ⟨4552644,4778757⟩,
  ⟨4552405,4778528⟩
]

theorem screenB577900Block01728_01760 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01728 screenB577900Boundary01760 screenB577900Rows01728_01760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 1728 screenB577900Rows01728_01760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows01760_01792 : List CellEndpoint := [
  ⟨4552166,4778300⟩,
  ⟨4551927,4778071⟩,
  ⟨4551689,4777843⟩,
  ⟨4551450,4777615⟩,
  ⟨4551212,4777387⟩,
  ⟨4550973,4777159⟩,
  ⟨4550735,4776931⟩,
  ⟨4550497,4776703⟩,
  ⟨4550259,4776475⟩,
  ⟨4550021,4776248⟩,
  ⟨4549784,4776020⟩,
  ⟨4549546,4775793⟩,
  ⟨4549308,4775566⟩,
  ⟨4549071,4775339⟩,
  ⟨4548834,4775112⟩,
  ⟨4548597,4774885⟩,
  ⟨4548360,4774658⟩,
  ⟨4548123,4774432⟩,
  ⟨4547886,4774205⟩,
  ⟨4547650,4773979⟩,
  ⟨4547413,4773753⟩,
  ⟨4547177,4773527⟩,
  ⟨4546941,4773301⟩,
  ⟨4546705,4773075⟩,
  ⟨4546469,4772849⟩,
  ⟨4546233,4772623⟩,
  ⟨4545997,4772398⟩,
  ⟨4545761,4772173⟩,
  ⟨4545526,4771947⟩,
  ⟨4545290,4771722⟩,
  ⟨4545055,4771497⟩,
  ⟨4544820,4771272⟩
]

theorem screenB577900Block01760_01792 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01760 screenB577900Boundary01792 screenB577900Rows01760_01792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 1760 screenB577900Rows01760_01792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows01792_01824 : List CellEndpoint := [
  ⟨4544585,4771047⟩,
  ⟨4544350,4770823⟩,
  ⟨4544115,4770598⟩,
  ⟨4543881,4770373⟩,
  ⟨4543646,4770149⟩,
  ⟨4543412,4769925⟩,
  ⟨4543177,4769701⟩,
  ⟨4542943,4769477⟩,
  ⟨4542709,4769253⟩,
  ⟨4542475,4769029⟩,
  ⟨4542241,4768805⟩,
  ⟨4542007,4768582⟩,
  ⟨4541774,4768358⟩,
  ⟨4541540,4768135⟩,
  ⟨4541307,4767912⟩,
  ⟨4541074,4767689⟩,
  ⟨4540841,4767466⟩,
  ⟨4540608,4767243⟩,
  ⟨4540375,4767020⟩,
  ⟨4540142,4766797⟩,
  ⟨4539909,4766575⟩,
  ⟨4539677,4766352⟩,
  ⟨4539444,4766130⟩,
  ⟨4539212,4765908⟩,
  ⟨4538980,4765686⟩,
  ⟨4538748,4765464⟩,
  ⟨4538516,4765242⟩,
  ⟨4538284,4765020⟩,
  ⟨4538052,4764798⟩,
  ⟨4537821,4764577⟩,
  ⟨4537589,4764356⟩,
  ⟨4537358,4764134⟩
]

theorem screenB577900Block01792_01824 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01792 screenB577900Boundary01824 screenB577900Rows01792_01824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 1792 screenB577900Rows01792_01824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows01824_01856 : List CellEndpoint := [
  ⟨4537127,4763913⟩,
  ⟨4536895,4763692⟩,
  ⟨4536664,4763471⟩,
  ⟨4536433,4763250⟩,
  ⟨4536203,4763029⟩,
  ⟨4535972,4762809⟩,
  ⟨4535741,4762588⟩,
  ⟨4535511,4762368⟩,
  ⟨4535281,4762148⟩,
  ⟨4535050,4761927⟩,
  ⟨4534820,4761707⟩,
  ⟨4534590,4761487⟩,
  ⟨4534360,4761267⟩,
  ⟨4534131,4761048⟩,
  ⟨4533901,4760828⟩,
  ⟨4533672,4760608⟩,
  ⟨4533442,4760389⟩,
  ⟨4533213,4760170⟩,
  ⟨4532984,4759951⟩,
  ⟨4532755,4759731⟩,
  ⟨4532526,4759513⟩,
  ⟨4532297,4759294⟩,
  ⟨4532068,4759075⟩,
  ⟨4531839,4758856⟩,
  ⟨4531611,4758638⟩,
  ⟨4531382,4758419⟩,
  ⟨4531154,4758201⟩,
  ⟨4530926,4757983⟩,
  ⟨4530698,4757765⟩,
  ⟨4530470,4757547⟩,
  ⟨4530242,4757329⟩,
  ⟨4530014,4757111⟩
]

theorem screenB577900Block01824_01856 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01824 screenB577900Boundary01856 screenB577900Rows01824_01856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 1824 screenB577900Rows01824_01856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows01856_01888 : List CellEndpoint := [
  ⟨4529787,4756893⟩,
  ⟨4529559,4756676⟩,
  ⟨4529332,4756458⟩,
  ⟨4529105,4756241⟩,
  ⟨4528878,4756024⟩,
  ⟨4528650,4755806⟩,
  ⟨4528424,4755589⟩,
  ⟨4528197,4755373⟩,
  ⟨4527970,4755156⟩,
  ⟨4527743,4754939⟩,
  ⟨4527517,4754722⟩,
  ⟨4527290,4754506⟩,
  ⟨4527064,4754290⟩,
  ⟨4526838,4754073⟩,
  ⟨4526612,4753857⟩,
  ⟨4526386,4753641⟩,
  ⟨4526160,4753425⟩,
  ⟨4525934,4753209⟩,
  ⟨4525709,4752993⟩,
  ⟨4525483,4752778⟩,
  ⟨4525258,4752562⟩,
  ⟨4525033,4752347⟩,
  ⟨4524808,4752132⟩,
  ⟨4524582,4751916⟩,
  ⟨4524358,4751701⟩,
  ⟨4524133,4751486⟩,
  ⟨4523908,4751271⟩,
  ⟨4523683,4751057⟩,
  ⟨4523459,4750842⟩,
  ⟨4523234,4750627⟩,
  ⟨4523010,4750413⟩,
  ⟨4522786,4750198⟩
]

theorem screenB577900Block01856_01888 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01856 screenB577900Boundary01888 screenB577900Rows01856_01888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 1856 screenB577900Rows01856_01888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows01888_01920 : List CellEndpoint := [
  ⟨4522562,4749984⟩,
  ⟨4522338,4749770⟩,
  ⟨4522114,4749556⟩,
  ⟨4521890,4749342⟩,
  ⟨4521667,4749128⟩,
  ⟨4521443,4748914⟩,
  ⟨4521220,4748701⟩,
  ⟨4520996,4748487⟩,
  ⟨4520773,4748274⟩,
  ⟨4520550,4748060⟩,
  ⟨4520327,4747847⟩,
  ⟨4520104,4747634⟩,
  ⟨4519881,4747421⟩,
  ⟨4519659,4747208⟩,
  ⟨4519436,4746995⟩,
  ⟨4519214,4746782⟩,
  ⟨4518991,4746570⟩,
  ⟨4518769,4746357⟩,
  ⟨4518547,4746145⟩,
  ⟨4518325,4745933⟩,
  ⟨4518103,4745720⟩,
  ⟨4517881,4745508⟩,
  ⟨4517659,4745296⟩,
  ⟨4517438,4745084⟩,
  ⟨4517216,4744873⟩,
  ⟨4516995,4744661⟩,
  ⟨4516773,4744449⟩,
  ⟨4516552,4744238⟩,
  ⟨4516331,4744027⟩,
  ⟨4516110,4743815⟩,
  ⟨4515889,4743604⟩,
  ⟨4515668,4743393⟩
]

theorem screenB577900Block01888_01920 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01888 screenB577900Boundary01920 screenB577900Rows01888_01920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 1888 screenB577900Rows01888_01920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows01920_01952 : List CellEndpoint := [
  ⟨4515448,4743182⟩,
  ⟨4515227,4742971⟩,
  ⟨4515007,4742760⟩,
  ⟨4514786,4742550⟩,
  ⟨4514566,4742339⟩,
  ⟨4514346,4742129⟩,
  ⟨4514126,4741918⟩,
  ⟨4513906,4741708⟩,
  ⟨4513686,4741498⟩,
  ⟨4513466,4741288⟩,
  ⟨4513247,4741078⟩,
  ⟨4513027,4740868⟩,
  ⟨4512808,4740658⟩,
  ⟨4512589,4740448⟩,
  ⟨4512369,4740239⟩,
  ⟨4512150,4740029⟩,
  ⟨4511931,4739820⟩,
  ⟨4511712,4739611⟩,
  ⟨4511494,4739402⟩,
  ⟨4511275,4739192⟩,
  ⟨4511056,4738983⟩,
  ⟨4510838,4738775⟩,
  ⟨4510619,4738566⟩,
  ⟨4510401,4738357⟩,
  ⟨4510183,4738149⟩,
  ⟨4509965,4737940⟩,
  ⟨4509747,4737732⟩,
  ⟨4509529,4737523⟩,
  ⟨4509311,4737315⟩,
  ⟨4509094,4737107⟩,
  ⟨4508876,4736899⟩,
  ⟨4508659,4736691⟩
]

theorem screenB577900Block01920_01952 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01920 screenB577900Boundary01952 screenB577900Rows01920_01952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 1920 screenB577900Rows01920_01952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows01952_01984 : List CellEndpoint := [
  ⟨4508441,4736483⟩,
  ⟨4508224,4736276⟩,
  ⟨4508007,4736068⟩,
  ⟨4507790,4735861⟩,
  ⟨4507573,4735653⟩,
  ⟨4507356,4735446⟩,
  ⟨4507139,4735239⟩,
  ⟨4506923,4735032⟩,
  ⟨4506706,4734825⟩,
  ⟨4506490,4734618⟩,
  ⟨4506273,4734411⟩,
  ⟨4506057,4734204⟩,
  ⟨4505841,4733998⟩,
  ⟨4505625,4733791⟩,
  ⟨4505409,4733585⟩,
  ⟨4505193,4733378⟩,
  ⟨4504977,4733172⟩,
  ⟨4504762,4732966⟩,
  ⟨4504546,4732760⟩,
  ⟨4504331,4732554⟩,
  ⟨4504115,4732348⟩,
  ⟨4503900,4732142⟩,
  ⟨4503685,4731937⟩,
  ⟨4503470,4731731⟩,
  ⟨4503255,4731526⟩,
  ⟨4503040,4731320⟩,
  ⟨4502825,4731115⟩,
  ⟨4502611,4730910⟩,
  ⟨4502396,4730705⟩,
  ⟨4502182,4730500⟩,
  ⟨4501967,4730295⟩,
  ⟨4501753,4730090⟩
]

theorem screenB577900Block01952_01984 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01952 screenB577900Boundary01984 screenB577900Rows01952_01984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 1952 screenB577900Rows01952_01984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows01984_02016 : List CellEndpoint := [
  ⟨4501539,4729885⟩,
  ⟨4501325,4729681⟩,
  ⟨4501111,4729476⟩,
  ⟨4500897,4729272⟩,
  ⟨4500683,4729067⟩,
  ⟨4500469,4728863⟩,
  ⟨4500256,4728659⟩,
  ⟨4500042,4728455⟩,
  ⟨4499829,4728251⟩,
  ⟨4499616,4728047⟩,
  ⟨4499403,4727843⟩,
  ⟨4499190,4727640⟩,
  ⟨4498977,4727436⟩,
  ⟨4498764,4727233⟩,
  ⟨4498551,4727029⟩,
  ⟨4498338,4726826⟩,
  ⟨4498126,4726623⟩,
  ⟨4497913,4726420⟩,
  ⟨4497701,4726217⟩,
  ⟨4497488,4726014⟩,
  ⟨4497276,4725811⟩,
  ⟨4497064,4725608⟩,
  ⟨4496852,4725406⟩,
  ⟨4496640,4725203⟩,
  ⟨4496428,4725001⟩,
  ⟨4496217,4724798⟩,
  ⟨4496005,4724596⟩,
  ⟨4495793,4724394⟩,
  ⟨4495582,4724192⟩,
  ⟨4495371,4723990⟩,
  ⟨4495159,4723788⟩,
  ⟨4494948,4723586⟩
]

theorem screenB577900Block01984_02016 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01984 screenB577900Boundary02016 screenB577900Rows01984_02016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 1984 screenB577900Rows01984_02016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows02016_02048 : List CellEndpoint := [
  ⟨4494737,4723384⟩,
  ⟨4494526,4723183⟩,
  ⟨4494315,4722981⟩,
  ⟨4494105,4722780⟩,
  ⟨4493894,4722579⟩,
  ⟨4493683,4722377⟩,
  ⟨4493473,4722176⟩,
  ⟨4493262,4721975⟩,
  ⟨4493052,4721774⟩,
  ⟨4492842,4721573⟩,
  ⟨4492632,4721372⟩,
  ⟨4492422,4721172⟩,
  ⟨4492212,4720971⟩,
  ⟨4492002,4720771⟩,
  ⟨4491792,4720570⟩,
  ⟨4491583,4720370⟩,
  ⟨4491373,4720170⟩,
  ⟨4491164,4719969⟩,
  ⟨4490954,4719769⟩,
  ⟨4490745,4719569⟩,
  ⟨4490536,4719369⟩,
  ⟨4490327,4719170⟩,
  ⟨4490118,4718970⟩,
  ⟨4489909,4718770⟩,
  ⟨4489700,4718571⟩,
  ⟨4489492,4718371⟩,
  ⟨4489283,4718172⟩,
  ⟨4489075,4717973⟩,
  ⟨4488866,4717774⟩,
  ⟨4488658,4717574⟩,
  ⟨4488450,4717376⟩,
  ⟨4488241,4717177⟩
]

theorem screenB577900Block02016_02048 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02016 screenB577900Boundary02048 screenB577900Rows02016_02048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 2016 screenB577900Rows02016_02048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows01024_01088 : List CellEndpoint := screenB577900Rows01024_01056++screenB577900Rows01056_01088
theorem screenB577900Block01024_01088 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01024 screenB577900Boundary01088 screenB577900Rows01024_01088 :=
  screenB577900Block01024_01056.append screenB577900Block01056_01088

def screenB577900Rows01088_01152 : List CellEndpoint := screenB577900Rows01088_01120++screenB577900Rows01120_01152
theorem screenB577900Block01088_01152 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01088 screenB577900Boundary01152 screenB577900Rows01088_01152 :=
  screenB577900Block01088_01120.append screenB577900Block01120_01152

def screenB577900Rows01024_01152 : List CellEndpoint := screenB577900Rows01024_01088++screenB577900Rows01088_01152
theorem screenB577900Block01024_01152 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01024 screenB577900Boundary01152 screenB577900Rows01024_01152 :=
  screenB577900Block01024_01088.append screenB577900Block01088_01152

def screenB577900Rows01152_01216 : List CellEndpoint := screenB577900Rows01152_01184++screenB577900Rows01184_01216
theorem screenB577900Block01152_01216 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01152 screenB577900Boundary01216 screenB577900Rows01152_01216 :=
  screenB577900Block01152_01184.append screenB577900Block01184_01216

def screenB577900Rows01216_01280 : List CellEndpoint := screenB577900Rows01216_01248++screenB577900Rows01248_01280
theorem screenB577900Block01216_01280 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01216 screenB577900Boundary01280 screenB577900Rows01216_01280 :=
  screenB577900Block01216_01248.append screenB577900Block01248_01280

def screenB577900Rows01152_01280 : List CellEndpoint := screenB577900Rows01152_01216++screenB577900Rows01216_01280
theorem screenB577900Block01152_01280 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01152 screenB577900Boundary01280 screenB577900Rows01152_01280 :=
  screenB577900Block01152_01216.append screenB577900Block01216_01280

def screenB577900Rows01024_01280 : List CellEndpoint := screenB577900Rows01024_01152++screenB577900Rows01152_01280
theorem screenB577900Block01024_01280 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01024 screenB577900Boundary01280 screenB577900Rows01024_01280 :=
  screenB577900Block01024_01152.append screenB577900Block01152_01280

def screenB577900Rows01280_01344 : List CellEndpoint := screenB577900Rows01280_01312++screenB577900Rows01312_01344
theorem screenB577900Block01280_01344 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01280 screenB577900Boundary01344 screenB577900Rows01280_01344 :=
  screenB577900Block01280_01312.append screenB577900Block01312_01344

def screenB577900Rows01344_01408 : List CellEndpoint := screenB577900Rows01344_01376++screenB577900Rows01376_01408
theorem screenB577900Block01344_01408 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01344 screenB577900Boundary01408 screenB577900Rows01344_01408 :=
  screenB577900Block01344_01376.append screenB577900Block01376_01408

def screenB577900Rows01280_01408 : List CellEndpoint := screenB577900Rows01280_01344++screenB577900Rows01344_01408
theorem screenB577900Block01280_01408 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01280 screenB577900Boundary01408 screenB577900Rows01280_01408 :=
  screenB577900Block01280_01344.append screenB577900Block01344_01408

def screenB577900Rows01408_01472 : List CellEndpoint := screenB577900Rows01408_01440++screenB577900Rows01440_01472
theorem screenB577900Block01408_01472 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01408 screenB577900Boundary01472 screenB577900Rows01408_01472 :=
  screenB577900Block01408_01440.append screenB577900Block01440_01472

def screenB577900Rows01472_01536 : List CellEndpoint := screenB577900Rows01472_01504++screenB577900Rows01504_01536
theorem screenB577900Block01472_01536 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01472 screenB577900Boundary01536 screenB577900Rows01472_01536 :=
  screenB577900Block01472_01504.append screenB577900Block01504_01536

def screenB577900Rows01408_01536 : List CellEndpoint := screenB577900Rows01408_01472++screenB577900Rows01472_01536
theorem screenB577900Block01408_01536 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01408 screenB577900Boundary01536 screenB577900Rows01408_01536 :=
  screenB577900Block01408_01472.append screenB577900Block01472_01536

def screenB577900Rows01280_01536 : List CellEndpoint := screenB577900Rows01280_01408++screenB577900Rows01408_01536
theorem screenB577900Block01280_01536 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01280 screenB577900Boundary01536 screenB577900Rows01280_01536 :=
  screenB577900Block01280_01408.append screenB577900Block01408_01536

def screenB577900Rows01024_01536 : List CellEndpoint := screenB577900Rows01024_01280++screenB577900Rows01280_01536
theorem screenB577900Block01024_01536 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01024 screenB577900Boundary01536 screenB577900Rows01024_01536 :=
  screenB577900Block01024_01280.append screenB577900Block01280_01536

def screenB577900Rows01536_01600 : List CellEndpoint := screenB577900Rows01536_01568++screenB577900Rows01568_01600
theorem screenB577900Block01536_01600 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01536 screenB577900Boundary01600 screenB577900Rows01536_01600 :=
  screenB577900Block01536_01568.append screenB577900Block01568_01600

def screenB577900Rows01600_01664 : List CellEndpoint := screenB577900Rows01600_01632++screenB577900Rows01632_01664
theorem screenB577900Block01600_01664 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01600 screenB577900Boundary01664 screenB577900Rows01600_01664 :=
  screenB577900Block01600_01632.append screenB577900Block01632_01664

def screenB577900Rows01536_01664 : List CellEndpoint := screenB577900Rows01536_01600++screenB577900Rows01600_01664
theorem screenB577900Block01536_01664 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01536 screenB577900Boundary01664 screenB577900Rows01536_01664 :=
  screenB577900Block01536_01600.append screenB577900Block01600_01664

def screenB577900Rows01664_01728 : List CellEndpoint := screenB577900Rows01664_01696++screenB577900Rows01696_01728
theorem screenB577900Block01664_01728 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01664 screenB577900Boundary01728 screenB577900Rows01664_01728 :=
  screenB577900Block01664_01696.append screenB577900Block01696_01728

def screenB577900Rows01728_01792 : List CellEndpoint := screenB577900Rows01728_01760++screenB577900Rows01760_01792
theorem screenB577900Block01728_01792 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01728 screenB577900Boundary01792 screenB577900Rows01728_01792 :=
  screenB577900Block01728_01760.append screenB577900Block01760_01792

def screenB577900Rows01664_01792 : List CellEndpoint := screenB577900Rows01664_01728++screenB577900Rows01728_01792
theorem screenB577900Block01664_01792 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01664 screenB577900Boundary01792 screenB577900Rows01664_01792 :=
  screenB577900Block01664_01728.append screenB577900Block01728_01792

def screenB577900Rows01536_01792 : List CellEndpoint := screenB577900Rows01536_01664++screenB577900Rows01664_01792
theorem screenB577900Block01536_01792 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01536 screenB577900Boundary01792 screenB577900Rows01536_01792 :=
  screenB577900Block01536_01664.append screenB577900Block01664_01792

def screenB577900Rows01792_01856 : List CellEndpoint := screenB577900Rows01792_01824++screenB577900Rows01824_01856
theorem screenB577900Block01792_01856 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01792 screenB577900Boundary01856 screenB577900Rows01792_01856 :=
  screenB577900Block01792_01824.append screenB577900Block01824_01856

def screenB577900Rows01856_01920 : List CellEndpoint := screenB577900Rows01856_01888++screenB577900Rows01888_01920
theorem screenB577900Block01856_01920 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01856 screenB577900Boundary01920 screenB577900Rows01856_01920 :=
  screenB577900Block01856_01888.append screenB577900Block01888_01920

def screenB577900Rows01792_01920 : List CellEndpoint := screenB577900Rows01792_01856++screenB577900Rows01856_01920
theorem screenB577900Block01792_01920 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01792 screenB577900Boundary01920 screenB577900Rows01792_01920 :=
  screenB577900Block01792_01856.append screenB577900Block01856_01920

def screenB577900Rows01920_01984 : List CellEndpoint := screenB577900Rows01920_01952++screenB577900Rows01952_01984
theorem screenB577900Block01920_01984 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01920 screenB577900Boundary01984 screenB577900Rows01920_01984 :=
  screenB577900Block01920_01952.append screenB577900Block01952_01984

def screenB577900Rows01984_02048 : List CellEndpoint := screenB577900Rows01984_02016++screenB577900Rows02016_02048
theorem screenB577900Block01984_02048 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01984 screenB577900Boundary02048 screenB577900Rows01984_02048 :=
  screenB577900Block01984_02016.append screenB577900Block02016_02048

def screenB577900Rows01920_02048 : List CellEndpoint := screenB577900Rows01920_01984++screenB577900Rows01984_02048
theorem screenB577900Block01920_02048 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01920 screenB577900Boundary02048 screenB577900Rows01920_02048 :=
  screenB577900Block01920_01984.append screenB577900Block01984_02048

def screenB577900Rows01792_02048 : List CellEndpoint := screenB577900Rows01792_01920++screenB577900Rows01920_02048
theorem screenB577900Block01792_02048 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01792 screenB577900Boundary02048 screenB577900Rows01792_02048 :=
  screenB577900Block01792_01920.append screenB577900Block01920_02048

def screenB577900Rows01536_02048 : List CellEndpoint := screenB577900Rows01536_01792++screenB577900Rows01792_02048
theorem screenB577900Block01536_02048 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01536 screenB577900Boundary02048 screenB577900Rows01536_02048 :=
  screenB577900Block01536_01792.append screenB577900Block01792_02048

def screenB577900Rows01024_02048 : List CellEndpoint := screenB577900Rows01024_01536++screenB577900Rows01536_02048
theorem screenB577900Block01024_02048 : GridCertificateBlock screenB577900Parameters screenB577900Boundary01024 screenB577900Boundary02048 screenB577900Rows01024_02048 :=
  screenB577900Block01024_01536.append screenB577900Block01536_02048

end V8.RealModel.ScreenGrid
