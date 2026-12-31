import V8Math.ScreenB570600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB570600Rows01024_01056 : List CellEndpoint := [
  ⟨4772232,4989256⟩,
  ⟨4771839,4988879⟩,
  ⟨4771446,4988502⟩,
  ⟨4771054,4988125⟩,
  ⟨4770663,4987749⟩,
  ⟨4770272,4987374⟩,
  ⟨4769881,4986998⟩,
  ⟨4769490,4986623⟩,
  ⟨4769100,4986248⟩,
  ⟨4768710,4985874⟩,
  ⟨4768320,4985500⟩,
  ⟨4767931,4985126⟩,
  ⟨4767542,4984752⟩,
  ⟨4767154,4984379⟩,
  ⟨4766766,4984006⟩,
  ⟨4766378,4983634⟩,
  ⟨4765990,4983262⟩,
  ⟨4765603,4982890⟩,
  ⟨4765216,4982519⟩,
  ⟨4764830,4982148⟩,
  ⟨4764444,4981777⟩,
  ⟨4764058,4981406⟩,
  ⟨4763673,4981036⟩,
  ⟨4763287,4980666⟩,
  ⟨4762903,4980297⟩,
  ⟨4762518,4979928⟩,
  ⟨4762134,4979559⟩,
  ⟨4761750,4979190⟩,
  ⟨4761367,4978822⟩,
  ⟨4760984,4978454⟩,
  ⟨4760601,4978087⟩,
  ⟨4760219,4977720⟩
]

theorem screenB570600Block01024_01056 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01024 screenB570600Boundary01056 screenB570600Rows01024_01056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 1024 screenB570600Rows01024_01056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows01056_01088 : List CellEndpoint := [
  ⟨4759837,4977353⟩,
  ⟨4759455,4976986⟩,
  ⟨4759074,4976620⟩,
  ⟨4758693,4976254⟩,
  ⟨4758312,4975889⟩,
  ⟨4757931,4975523⟩,
  ⟨4757551,4975158⟩,
  ⟨4757172,4974794⟩,
  ⟨4756792,4974429⟩,
  ⟨4756413,4974065⟩,
  ⟨4756034,4973702⟩,
  ⟨4755656,4973338⟩,
  ⟨4755278,4972975⟩,
  ⟨4754900,4972613⟩,
  ⟨4754522,4972250⟩,
  ⟨4754145,4971888⟩,
  ⟨4753769,4971526⟩,
  ⟨4753392,4971165⟩,
  ⟨4753016,4970804⟩,
  ⟨4752640,4970443⟩,
  ⟨4752264,4970082⟩,
  ⟨4751889,4969722⟩,
  ⟨4751514,4969362⟩,
  ⟨4751140,4969002⟩,
  ⟨4750766,4968643⟩,
  ⟨4750392,4968284⟩,
  ⟨4750018,4967925⟩,
  ⟨4749645,4967567⟩,
  ⟨4749272,4967209⟩,
  ⟨4748899,4966851⟩,
  ⟨4748527,4966494⟩,
  ⟨4748155,4966137⟩
]

theorem screenB570600Block01056_01088 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01056 screenB570600Boundary01088 screenB570600Rows01056_01088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 1056 screenB570600Rows01056_01088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows01088_01120 : List CellEndpoint := [
  ⟨4747783,4965780⟩,
  ⟨4747412,4965423⟩,
  ⟨4747041,4965067⟩,
  ⟨4746670,4964711⟩,
  ⟨4746299,4964355⟩,
  ⟨4745929,4964000⟩,
  ⟨4745559,4963645⟩,
  ⟨4745190,4963290⟩,
  ⟨4744821,4962936⟩,
  ⟨4744452,4962582⟩,
  ⟨4744083,4962228⟩,
  ⟨4743715,4961874⟩,
  ⟨4743347,4961521⟩,
  ⟨4742979,4961168⟩,
  ⟨4742612,4960815⟩,
  ⟨4742245,4960463⟩,
  ⟨4741878,4960111⟩,
  ⟨4741512,4959759⟩,
  ⟨4741145,4959408⟩,
  ⟨4740780,4959057⟩,
  ⟨4740414,4958706⟩,
  ⟨4740049,4958355⟩,
  ⟨4739684,4958005⟩,
  ⟨4739319,4957655⟩,
  ⟨4738955,4957305⟩,
  ⟨4738591,4956956⟩,
  ⟨4738227,4956607⟩,
  ⟨4737864,4956258⟩,
  ⟨4737501,4955909⟩,
  ⟨4737138,4955561⟩,
  ⟨4736775,4955213⟩,
  ⟨4736413,4954865⟩
]

theorem screenB570600Block01088_01120 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01088 screenB570600Boundary01120 screenB570600Rows01088_01120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 1088 screenB570600Rows01088_01120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows01120_01152 : List CellEndpoint := [
  ⟨4736051,4954518⟩,
  ⟨4735690,4954171⟩,
  ⟨4735328,4953824⟩,
  ⟨4734967,4953478⟩,
  ⟨4734607,4953131⟩,
  ⟨4734246,4952785⟩,
  ⟨4733886,4952440⟩,
  ⟨4733526,4952094⟩,
  ⟨4733167,4951749⟩,
  ⟨4732807,4951404⟩,
  ⟨4732448,4951060⟩,
  ⟨4732090,4950716⟩,
  ⟨4731731,4950372⟩,
  ⟨4731373,4950028⟩,
  ⟨4731015,4949684⟩,
  ⟨4730658,4949341⟩,
  ⟨4730301,4948998⟩,
  ⟨4729944,4948656⟩,
  ⟨4729587,4948314⟩,
  ⟨4729231,4947972⟩,
  ⟨4728875,4947630⟩,
  ⟨4728519,4947288⟩,
  ⟨4728163,4946947⟩,
  ⟨4727808,4946606⟩,
  ⟨4727453,4946266⟩,
  ⟨4727098,4945925⟩,
  ⟨4726744,4945585⟩,
  ⟨4726390,4945245⟩,
  ⟨4726036,4944906⟩,
  ⟨4725683,4944567⟩,
  ⟨4725329,4944228⟩,
  ⟨4724977,4943889⟩
]

theorem screenB570600Block01120_01152 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01120 screenB570600Boundary01152 screenB570600Rows01120_01152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 1120 screenB570600Rows01120_01152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows01152_01184 : List CellEndpoint := [
  ⟨4724624,4943551⟩,
  ⟨4724272,4943212⟩,
  ⟨4723919,4942875⟩,
  ⟨4723568,4942537⟩,
  ⟨4723216,4942200⟩,
  ⟨4722865,4941862⟩,
  ⟨4722514,4941526⟩,
  ⟨4722163,4941189⟩,
  ⟨4721813,4940853⟩,
  ⟨4721463,4940517⟩,
  ⟨4721113,4940181⟩,
  ⟨4720763,4939846⟩,
  ⟨4720414,4939510⟩,
  ⟨4720065,4939176⟩,
  ⟨4719716,4938841⟩,
  ⟨4719367,4938506⟩,
  ⟨4719019,4938172⟩,
  ⟨4718671,4937838⟩,
  ⟨4718324,4937505⟩,
  ⟨4717976,4937172⟩,
  ⟨4717629,4936838⟩,
  ⟨4717282,4936506⟩,
  ⟨4716936,4936173⟩,
  ⟨4716589,4935841⟩,
  ⟨4716243,4935509⟩,
  ⟨4715898,4935177⟩,
  ⟨4715552,4934846⟩,
  ⟨4715207,4934514⟩,
  ⟨4714862,4934183⟩,
  ⟨4714517,4933853⟩,
  ⟨4714173,4933522⟩,
  ⟨4713829,4933192⟩
]

theorem screenB570600Block01152_01184 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01152 screenB570600Boundary01184 screenB570600Rows01152_01184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 1152 screenB570600Rows01152_01184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows01184_01216 : List CellEndpoint := [
  ⟨4713485,4932862⟩,
  ⟨4713141,4932532⟩,
  ⟨4712798,4932203⟩,
  ⟨4712455,4931874⟩,
  ⟨4712112,4931545⟩,
  ⟨4711769,4931216⟩,
  ⟨4711427,4930888⟩,
  ⟨4711085,4930560⟩,
  ⟨4710743,4930232⟩,
  ⟨4710402,4929904⟩,
  ⟨4710060,4929577⟩,
  ⟨4709720,4929249⟩,
  ⟨4709379,4928923⟩,
  ⟨4709038,4928596⟩,
  ⟨4708698,4928270⟩,
  ⟨4708358,4927943⟩,
  ⟨4708019,4927618⟩,
  ⟨4707679,4927292⟩,
  ⟨4707340,4926967⟩,
  ⟨4707001,4926642⟩,
  ⟨4706662,4926317⟩,
  ⟨4706324,4925992⟩,
  ⟨4705986,4925668⟩,
  ⟨4705648,4925344⟩,
  ⟨4705311,4925020⟩,
  ⟨4704973,4924696⟩,
  ⟨4704636,4924373⟩,
  ⟨4704299,4924050⟩,
  ⟨4703963,4923727⟩,
  ⟨4703626,4923404⟩,
  ⟨4703290,4923082⟩,
  ⟨4702955,4922760⟩
]

theorem screenB570600Block01184_01216 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01184 screenB570600Boundary01216 screenB570600Rows01184_01216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 1184 screenB570600Rows01184_01216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows01216_01248 : List CellEndpoint := [
  ⟨4702619,4922438⟩,
  ⟨4702284,4922116⟩,
  ⟨4701949,4921795⟩,
  ⟨4701614,4921473⟩,
  ⟨4701279,4921153⟩,
  ⟨4700945,4920832⟩,
  ⟨4700611,4920511⟩,
  ⟨4700277,4920191⟩,
  ⟨4699944,4919871⟩,
  ⟨4699610,4919552⟩,
  ⟨4699277,4919232⟩,
  ⟨4698945,4918913⟩,
  ⟨4698612,4918594⟩,
  ⟨4698280,4918275⟩,
  ⟨4697948,4917957⟩,
  ⟨4697616,4917638⟩,
  ⟨4697284,4917320⟩,
  ⟨4696953,4917003⟩,
  ⟨4696622,4916685⟩,
  ⟨4696291,4916368⟩,
  ⟨4695961,4916051⟩,
  ⟨4695630,4915734⟩,
  ⟨4695300,4915417⟩,
  ⟨4694970,4915101⟩,
  ⟨4694641,4914785⟩,
  ⟨4694311,4914469⟩,
  ⟨4693982,4914153⟩,
  ⟨4693653,4913838⟩,
  ⟨4693325,4913523⟩,
  ⟨4692997,4913208⟩,
  ⟨4692668,4912893⟩,
  ⟨4692341,4912579⟩
]

theorem screenB570600Block01216_01248 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01216 screenB570600Boundary01248 screenB570600Rows01216_01248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 1216 screenB570600Rows01216_01248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows01248_01280 : List CellEndpoint := [
  ⟨4692013,4912264⟩,
  ⟨4691685,4911950⟩,
  ⟨4691358,4911637⟩,
  ⟨4691031,4911323⟩,
  ⟨4690705,4911010⟩,
  ⟨4690378,4910697⟩,
  ⟨4690052,4910384⟩,
  ⟨4689726,4910071⟩,
  ⟨4689400,4909759⟩,
  ⟨4689075,4909447⟩,
  ⟨4688750,4909135⟩,
  ⟨4688425,4908823⟩,
  ⟨4688100,4908511⟩,
  ⟨4687775,4908200⟩,
  ⟨4687451,4907889⟩,
  ⟨4687127,4907578⟩,
  ⟨4686803,4907268⟩,
  ⟨4686480,4906958⟩,
  ⟨4686156,4906647⟩,
  ⟨4685833,4906338⟩,
  ⟨4685510,4906028⟩,
  ⟨4685188,4905719⟩,
  ⟨4684865,4905409⟩,
  ⟨4684543,4905100⟩,
  ⟨4684221,4904792⟩,
  ⟨4683899,4904483⟩,
  ⟨4683578,4904175⟩,
  ⟨4683257,4903867⟩,
  ⟨4682936,4903559⟩,
  ⟨4682615,4903251⟩,
  ⟨4682294,4902944⟩,
  ⟨4681974,4902637⟩
]

theorem screenB570600Block01248_01280 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01248 screenB570600Boundary01280 screenB570600Rows01248_01280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 1248 screenB570600Rows01248_01280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows01280_01312 : List CellEndpoint := [
  ⟨4681654,4902330⟩,
  ⟨4681334,4902023⟩,
  ⟨4681014,4901716⟩,
  ⟨4680695,4901410⟩,
  ⟨4680376,4901104⟩,
  ⟨4680057,4900798⟩,
  ⟨4679738,4900493⟩,
  ⟨4679419,4900187⟩,
  ⟨4679101,4899882⟩,
  ⟨4678783,4899577⟩,
  ⟨4678465,4899272⟩,
  ⟨4678148,4898968⟩,
  ⟨4677830,4898663⟩,
  ⟨4677513,4898359⟩,
  ⟨4677196,4898055⟩,
  ⟨4676879,4897752⟩,
  ⟨4676563,4897448⟩,
  ⟨4676247,4897145⟩,
  ⟨4675931,4896842⟩,
  ⟨4675615,4896539⟩,
  ⟨4675299,4896237⟩,
  ⟨4674984,4895934⟩,
  ⟨4674669,4895632⟩,
  ⟨4674354,4895330⟩,
  ⟨4674039,4895028⟩,
  ⟨4673725,4894727⟩,
  ⟨4673411,4894426⟩,
  ⟨4673097,4894125⟩,
  ⟨4672783,4893824⟩,
  ⟨4672469,4893523⟩,
  ⟨4672156,4893223⟩,
  ⟨4671843,4892922⟩
]

theorem screenB570600Block01280_01312 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01280 screenB570600Boundary01312 screenB570600Rows01280_01312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 1280 screenB570600Rows01280_01312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows01312_01344 : List CellEndpoint := [
  ⟨4671530,4892622⟩,
  ⟨4671217,4892322⟩,
  ⟨4670905,4892023⟩,
  ⟨4670592,4891724⟩,
  ⟨4670280,4891424⟩,
  ⟨4669968,4891125⟩,
  ⟨4669657,4890827⟩,
  ⟨4669345,4890528⟩,
  ⟨4669034,4890230⟩,
  ⟨4668723,4889932⟩,
  ⟨4668412,4889634⟩,
  ⟨4668102,4889336⟩,
  ⟨4667792,4889038⟩,
  ⟨4667481,4888741⟩,
  ⟨4667172,4888444⟩,
  ⟨4666862,4888147⟩,
  ⟨4666552,4887850⟩,
  ⟨4666243,4887554⟩,
  ⟨4665934,4887258⟩,
  ⟨4665625,4886962⟩,
  ⟨4665317,4886666⟩,
  ⟨4665008,4886370⟩,
  ⟨4664700,4886075⟩,
  ⟨4664392,4885780⟩,
  ⟨4664084,4885484⟩,
  ⟨4663777,4885190⟩,
  ⟨4663470,4884895⟩,
  ⟨4663162,4884601⟩,
  ⟨4662855,4884306⟩,
  ⟨4662549,4884012⟩,
  ⟨4662242,4883719⟩,
  ⟨4661936,4883425⟩
]

theorem screenB570600Block01312_01344 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01312 screenB570600Boundary01344 screenB570600Rows01312_01344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 1312 screenB570600Rows01312_01344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows01344_01376 : List CellEndpoint := [
  ⟨4661630,4883132⟩,
  ⟨4661324,4882838⟩,
  ⟨4661018,4882545⟩,
  ⟨4660713,4882253⟩,
  ⟨4660408,4881960⟩,
  ⟨4660103,4881668⟩,
  ⟨4659798,4881375⟩,
  ⟨4659493,4881083⟩,
  ⟨4659189,4880792⟩,
  ⟨4658885,4880500⟩,
  ⟨4658581,4880209⟩,
  ⟨4658277,4879917⟩,
  ⟨4657973,4879626⟩,
  ⟨4657670,4879336⟩,
  ⟨4657367,4879045⟩,
  ⟨4657064,4878755⟩,
  ⟨4656761,4878464⟩,
  ⟨4656458,4878174⟩,
  ⟨4656156,4877884⟩,
  ⟨4655854,4877595⟩,
  ⟨4655552,4877305⟩,
  ⟨4655250,4877016⟩,
  ⟨4654948,4876727⟩,
  ⟨4654647,4876438⟩,
  ⟨4654346,4876150⟩,
  ⟨4654045,4875861⟩,
  ⟨4653744,4875573⟩,
  ⟨4653444,4875285⟩,
  ⟨4653143,4874997⟩,
  ⟨4652843,4874709⟩,
  ⟨4652543,4874422⟩,
  ⟨4652244,4874135⟩
]

theorem screenB570600Block01344_01376 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01344 screenB570600Boundary01376 screenB570600Rows01344_01376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 1344 screenB570600Rows01344_01376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows01376_01408 : List CellEndpoint := [
  ⟨4651944,4873848⟩,
  ⟨4651645,4873561⟩,
  ⟨4651346,4873274⟩,
  ⟨4651047,4872987⟩,
  ⟨4650748,4872701⟩,
  ⟨4650449,4872415⟩,
  ⟨4650151,4872129⟩,
  ⟨4649853,4871843⟩,
  ⟨4649555,4871558⟩,
  ⟨4649257,4871272⟩,
  ⟨4648960,4870987⟩,
  ⟨4648662,4870702⟩,
  ⟨4648365,4870417⟩,
  ⟨4648068,4870133⟩,
  ⟨4647771,4869848⟩,
  ⟨4647475,4869564⟩,
  ⟨4647178,4869280⟩,
  ⟨4646882,4868996⟩,
  ⟨4646586,4868713⟩,
  ⟨4646290,4868429⟩,
  ⟨4645995,4868146⟩,
  ⟨4645699,4867863⟩,
  ⟨4645404,4867580⟩,
  ⟨4645109,4867297⟩,
  ⟨4644814,4867015⟩,
  ⟨4644520,4866732⟩,
  ⟨4644225,4866450⟩,
  ⟨4643931,4866168⟩,
  ⟨4643637,4865886⟩,
  ⟨4643343,4865605⟩,
  ⟨4643050,4865323⟩,
  ⟨4642756,4865042⟩
]

theorem screenB570600Block01376_01408 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01376 screenB570600Boundary01408 screenB570600Rows01376_01408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 1376 screenB570600Rows01376_01408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows01408_01440 : List CellEndpoint := [
  ⟨4642463,4864761⟩,
  ⟨4642170,4864480⟩,
  ⟨4641877,4864200⟩,
  ⟨4641584,4863919⟩,
  ⟨4641292,4863639⟩,
  ⟨4640999,4863359⟩,
  ⟨4640707,4863079⟩,
  ⟨4640415,4862799⟩,
  ⟨4640123,4862519⟩,
  ⟨4639832,4862240⟩,
  ⟨4639540,4861961⟩,
  ⟨4639249,4861682⟩,
  ⟨4638958,4861403⟩,
  ⟨4638667,4861124⟩,
  ⟨4638377,4860846⟩,
  ⟨4638086,4860567⟩,
  ⟨4637796,4860289⟩,
  ⟨4637506,4860011⟩,
  ⟨4637216,4859734⟩,
  ⟨4636926,4859456⟩,
  ⟨4636637,4859179⟩,
  ⟨4636348,4858901⟩,
  ⟨4636058,4858624⟩,
  ⟨4635769,4858347⟩,
  ⟨4635481,4858071⟩,
  ⟨4635192,4857794⟩,
  ⟨4634904,4857518⟩,
  ⟨4634615,4857242⟩,
  ⟨4634327,4856966⟩,
  ⟨4634040,4856690⟩,
  ⟨4633752,4856414⟩,
  ⟨4633464,4856139⟩
]

theorem screenB570600Block01408_01440 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01408 screenB570600Boundary01440 screenB570600Rows01408_01440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 1408 screenB570600Rows01408_01440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows01440_01472 : List CellEndpoint := [
  ⟨4633177,4855864⟩,
  ⟨4632890,4855589⟩,
  ⟨4632603,4855314⟩,
  ⟨4632316,4855039⟩,
  ⟨4632030,4854764⟩,
  ⟨4631743,4854490⟩,
  ⟨4631457,4854216⟩,
  ⟨4631171,4853942⟩,
  ⟨4630885,4853668⟩,
  ⟨4630600,4853394⟩,
  ⟨4630314,4853121⟩,
  ⟨4630029,4852847⟩,
  ⟨4629744,4852574⟩,
  ⟨4629459,4852301⟩,
  ⟨4629174,4852028⟩,
  ⟨4628889,4851756⟩,
  ⟨4628605,4851483⟩,
  ⟨4628321,4851211⟩,
  ⟨4628037,4850939⟩,
  ⟨4627753,4850667⟩,
  ⟨4627469,4850395⟩,
  ⟨4627186,4850123⟩,
  ⟨4626902,4849852⟩,
  ⟨4626619,4849581⟩,
  ⟨4626336,4849310⟩,
  ⟨4626053,4849039⟩,
  ⟨4625771,4848768⟩,
  ⟨4625488,4848497⟩,
  ⟨4625206,4848227⟩,
  ⟨4624924,4847957⟩,
  ⟨4624642,4847687⟩,
  ⟨4624360,4847417⟩
]

theorem screenB570600Block01440_01472 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01440 screenB570600Boundary01472 screenB570600Rows01440_01472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 1440 screenB570600Rows01440_01472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows01472_01504 : List CellEndpoint := [
  ⟨4624079,4847147⟩,
  ⟨4623797,4846877⟩,
  ⟨4623516,4846608⟩,
  ⟨4623235,4846339⟩,
  ⟨4622954,4846070⟩,
  ⟨4622673,4845801⟩,
  ⟨4622393,4845532⟩,
  ⟨4622113,4845264⟩,
  ⟨4621832,4844995⟩,
  ⟨4621552,4844727⟩,
  ⟨4621273,4844459⟩,
  ⟨4620993,4844191⟩,
  ⟨4620713,4843923⟩,
  ⟨4620434,4843656⟩,
  ⟨4620155,4843388⟩,
  ⟨4619876,4843121⟩,
  ⟨4619597,4842854⟩,
  ⟨4619319,4842587⟩,
  ⟨4619040,4842321⟩,
  ⟨4618762,4842054⟩,
  ⟨4618484,4841788⟩,
  ⟨4618206,4841521⟩,
  ⟨4617928,4841255⟩,
  ⟨4617651,4840989⟩,
  ⟨4617373,4840724⟩,
  ⟨4617096,4840458⟩,
  ⟨4616819,4840193⟩,
  ⟨4616542,4839927⟩,
  ⟨4616265,4839662⟩,
  ⟨4615989,4839397⟩,
  ⟨4615712,4839133⟩,
  ⟨4615436,4838868⟩
]

theorem screenB570600Block01472_01504 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01472 screenB570600Boundary01504 screenB570600Rows01472_01504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 1472 screenB570600Rows01472_01504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows01504_01536 : List CellEndpoint := [
  ⟨4615160,4838604⟩,
  ⟨4614884,4838339⟩,
  ⟨4614608,4838075⟩,
  ⟨4614333,4837811⟩,
  ⟨4614057,4837548⟩,
  ⟨4613782,4837284⟩,
  ⟨4613507,4837021⟩,
  ⟨4613232,4836757⟩,
  ⟨4612957,4836494⟩,
  ⟨4612683,4836231⟩,
  ⟨4612408,4835968⟩,
  ⟨4612134,4835706⟩,
  ⟨4611860,4835443⟩,
  ⟨4611586,4835181⟩,
  ⟨4611312,4834919⟩,
  ⟨4611039,4834657⟩,
  ⟨4610765,4834395⟩,
  ⟨4610492,4834133⟩,
  ⟨4610219,4833872⟩,
  ⟨4609946,4833610⟩,
  ⟨4609673,4833349⟩,
  ⟨4609401,4833088⟩,
  ⟨4609128,4832827⟩,
  ⟨4608856,4832566⟩,
  ⟨4608584,4832306⟩,
  ⟨4608312,4832045⟩,
  ⟨4608040,4831785⟩,
  ⟨4607769,4831525⟩,
  ⟨4607497,4831265⟩,
  ⟨4607226,4831005⟩,
  ⟨4606955,4830746⟩,
  ⟨4606684,4830486⟩
]

theorem screenB570600Block01504_01536 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01504 screenB570600Boundary01536 screenB570600Rows01504_01536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 1504 screenB570600Rows01504_01536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows01536_01568 : List CellEndpoint := [
  ⟨4606413,4830227⟩,
  ⟨4606143,4829968⟩,
  ⟨4605872,4829709⟩,
  ⟨4605602,4829450⟩,
  ⟨4605332,4829191⟩,
  ⟨4605062,4828932⟩,
  ⟨4604792,4828674⟩,
  ⟨4604522,4828416⟩,
  ⟨4604253,4828158⟩,
  ⟨4603983,4827900⟩,
  ⟨4603714,4827642⟩,
  ⟨4603445,4827384⟩,
  ⟨4603176,4827127⟩,
  ⟨4602907,4826870⟩,
  ⟨4602639,4826612⟩,
  ⟨4602371,4826355⟩,
  ⟨4602102,4826098⟩,
  ⟨4601834,4825842⟩,
  ⟨4601566,4825585⟩,
  ⟨4601299,4825329⟩,
  ⟨4601031,4825073⟩,
  ⟨4600763,4824816⟩,
  ⟨4600496,4824561⟩,
  ⟨4600229,4824305⟩,
  ⟨4599962,4824049⟩,
  ⟨4599695,4823794⟩,
  ⟨4599429,4823538⟩,
  ⟨4599162,4823283⟩,
  ⟨4598896,4823028⟩,
  ⟨4598630,4822773⟩,
  ⟨4598364,4822518⟩,
  ⟨4598098,4822264⟩
]

theorem screenB570600Block01536_01568 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01536 screenB570600Boundary01568 screenB570600Rows01536_01568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 1536 screenB570600Rows01536_01568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows01568_01600 : List CellEndpoint := [
  ⟨4597832,4822009⟩,
  ⟨4597566,4821755⟩,
  ⟨4597301,4821501⟩,
  ⟨4597036,4821247⟩,
  ⟨4596771,4820993⟩,
  ⟨4596506,4820739⟩,
  ⟨4596241,4820486⟩,
  ⟨4595976,4820232⟩,
  ⟨4595712,4819979⟩,
  ⟨4595447,4819726⟩,
  ⟨4595183,4819473⟩,
  ⟨4594919,4819220⟩,
  ⟨4594655,4818968⟩,
  ⟨4594392,4818715⟩,
  ⟨4594128,4818463⟩,
  ⟨4593865,4818211⟩,
  ⟨4593601,4817959⟩,
  ⟨4593338,4817707⟩,
  ⟨4593075,4817455⟩,
  ⟨4592812,4817203⟩,
  ⟨4592550,4816952⟩,
  ⟨4592287,4816700⟩,
  ⟨4592025,4816449⟩,
  ⟨4591763,4816198⟩,
  ⟨4591501,4815947⟩,
  ⟨4591239,4815697⟩,
  ⟨4590977,4815446⟩,
  ⟨4590715,4815196⟩,
  ⟨4590454,4814945⟩,
  ⟨4590193,4814695⟩,
  ⟨4589931,4814445⟩,
  ⟨4589670,4814195⟩
]

theorem screenB570600Block01568_01600 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01568 screenB570600Boundary01600 screenB570600Rows01568_01600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 1568 screenB570600Rows01568_01600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows01600_01632 : List CellEndpoint := [
  ⟨4589410,4813945⟩,
  ⟨4589149,4813696⟩,
  ⟨4588888,4813446⟩,
  ⟨4588628,4813197⟩,
  ⟨4588368,4812948⟩,
  ⟨4588108,4812699⟩,
  ⟨4587848,4812450⟩,
  ⟨4587588,4812201⟩,
  ⟨4587328,4811953⟩,
  ⟨4587069,4811704⟩,
  ⟨4586809,4811456⟩,
  ⟨4586550,4811208⟩,
  ⟨4586291,4810960⟩,
  ⟨4586032,4810712⟩,
  ⟨4585773,4810464⟩,
  ⟨4585515,4810217⟩,
  ⟨4585256,4809969⟩,
  ⟨4584998,4809722⟩,
  ⟨4584740,4809475⟩,
  ⟨4584481,4809228⟩,
  ⟨4584224,4808981⟩,
  ⟨4583966,4808734⟩,
  ⟨4583708,4808487⟩,
  ⟨4583451,4808241⟩,
  ⟨4583193,4807995⟩,
  ⟨4582936,4807748⟩,
  ⟨4582679,4807502⟩,
  ⟨4582422,4807256⟩,
  ⟨4582166,4807011⟩,
  ⟨4581909,4806765⟩,
  ⟨4581653,4806519⟩,
  ⟨4581396,4806274⟩
]

theorem screenB570600Block01600_01632 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01600 screenB570600Boundary01632 screenB570600Rows01600_01632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 1600 screenB570600Rows01600_01632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows01632_01664 : List CellEndpoint := [
  ⟨4581140,4806029⟩,
  ⟨4580884,4805784⟩,
  ⟨4580628,4805539⟩,
  ⟨4580372,4805294⟩,
  ⟨4580117,4805049⟩,
  ⟨4579861,4804805⟩,
  ⟨4579606,4804561⟩,
  ⟨4579351,4804316⟩,
  ⟨4579096,4804072⟩,
  ⟨4578841,4803828⟩,
  ⟨4578586,4803584⟩,
  ⟨4578332,4803341⟩,
  ⟨4578077,4803097⟩,
  ⟨4577823,4802854⟩,
  ⟨4577569,4802610⟩,
  ⟨4577315,4802367⟩,
  ⟨4577061,4802124⟩,
  ⟨4576807,4801881⟩,
  ⟨4576553,4801639⟩,
  ⟨4576300,4801396⟩,
  ⟨4576047,4801154⟩,
  ⟨4575793,4800911⟩,
  ⟨4575540,4800669⟩,
  ⟨4575287,4800427⟩,
  ⟨4575035,4800185⟩,
  ⟨4574782,4799943⟩,
  ⟨4574530,4799702⟩,
  ⟨4574277,4799460⟩,
  ⟨4574025,4799219⟩,
  ⟨4573773,4798977⟩,
  ⟨4573521,4798736⟩,
  ⟨4573269,4798495⟩
]

theorem screenB570600Block01632_01664 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01632 screenB570600Boundary01664 screenB570600Rows01632_01664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 1632 screenB570600Rows01632_01664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows01664_01696 : List CellEndpoint := [
  ⟨4573018,4798254⟩,
  ⟨4572766,4798014⟩,
  ⟨4572515,4797773⟩,
  ⟨4572263,4797533⟩,
  ⟨4572012,4797292⟩,
  ⟨4571761,4797052⟩,
  ⟨4571511,4796812⟩,
  ⟨4571260,4796572⟩,
  ⟨4571009,4796332⟩,
  ⟨4570759,4796093⟩,
  ⟨4570509,4795853⟩,
  ⟨4570258,4795614⟩,
  ⟨4570008,4795375⟩,
  ⟨4569759,4795135⟩,
  ⟨4569509,4794896⟩,
  ⟨4569259,4794658⟩,
  ⟨4569010,4794419⟩,
  ⟨4568761,4794180⟩,
  ⟨4568511,4793942⟩,
  ⟨4568262,4793703⟩,
  ⟨4568013,4793465⟩,
  ⟨4567765,4793227⟩,
  ⟨4567516,4792989⟩,
  ⟨4567267,4792751⟩,
  ⟨4567019,4792514⟩,
  ⟨4566771,4792276⟩,
  ⟨4566523,4792039⟩,
  ⟨4566275,4791801⟩,
  ⟨4566027,4791564⟩,
  ⟨4565779,4791327⟩,
  ⟨4565532,4791090⟩,
  ⟨4565284,4790853⟩
]

theorem screenB570600Block01664_01696 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01664 screenB570600Boundary01696 screenB570600Rows01664_01696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 1664 screenB570600Rows01664_01696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows01696_01728 : List CellEndpoint := [
  ⟨4565037,4790617⟩,
  ⟨4564790,4790380⟩,
  ⟨4564543,4790144⟩,
  ⟨4564296,4789907⟩,
  ⟨4564049,4789671⟩,
  ⟨4563802,4789435⟩,
  ⟨4563556,4789199⟩,
  ⟨4563309,4788964⟩,
  ⟨4563063,4788728⟩,
  ⟨4562817,4788493⟩,
  ⟨4562571,4788257⟩,
  ⟨4562325,4788022⟩,
  ⟨4562080,4787787⟩,
  ⟨4561834,4787552⟩,
  ⟨4561589,4787317⟩,
  ⟨4561343,4787082⟩,
  ⟨4561098,4786848⟩,
  ⟨4560853,4786613⟩,
  ⟨4560608,4786379⟩,
  ⟨4560363,4786144⟩,
  ⟨4560119,4785910⟩,
  ⟨4559874,4785676⟩,
  ⟨4559630,4785442⟩,
  ⟨4559385,4785209⟩,
  ⟨4559141,4784975⟩,
  ⟨4558897,4784742⟩,
  ⟨4558653,4784508⟩,
  ⟨4558410,4784275⟩,
  ⟨4558166,4784042⟩,
  ⟨4557922,4783809⟩,
  ⟨4557679,4783576⟩,
  ⟨4557436,4783343⟩
]

theorem screenB570600Block01696_01728 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01696 screenB570600Boundary01728 screenB570600Rows01696_01728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 1696 screenB570600Rows01696_01728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows01728_01760 : List CellEndpoint := [
  ⟨4557193,4783111⟩,
  ⟨4556950,4782878⟩,
  ⟨4556707,4782646⟩,
  ⟨4556464,4782414⟩,
  ⟨4556222,4782181⟩,
  ⟨4555979,4781949⟩,
  ⟨4555737,4781718⟩,
  ⟨4555495,4781486⟩,
  ⟨4555252,4781254⟩,
  ⟨4555010,4781023⟩,
  ⟨4554769,4780791⟩,
  ⟨4554527,4780560⟩,
  ⟨4554285,4780329⟩,
  ⟨4554044,4780098⟩,
  ⟨4553803,4779867⟩,
  ⟨4553561,4779636⟩,
  ⟨4553320,4779406⟩,
  ⟨4553079,4779175⟩,
  ⟨4552839,4778945⟩,
  ⟨4552598,4778714⟩,
  ⟨4552357,4778484⟩,
  ⟨4552117,4778254⟩,
  ⟨4551877,4778024⟩,
  ⟨4551636,4777795⟩,
  ⟨4551396,4777565⟩,
  ⟨4551156,4777335⟩,
  ⟨4550917,4777106⟩,
  ⟨4550677,4776877⟩,
  ⟨4550437,4776647⟩,
  ⟨4550198,4776418⟩,
  ⟨4549959,4776189⟩,
  ⟨4549719,4775960⟩
]

theorem screenB570600Block01728_01760 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01728 screenB570600Boundary01760 screenB570600Rows01728_01760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 1728 screenB570600Rows01728_01760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows01760_01792 : List CellEndpoint := [
  ⟨4549480,4775732⟩,
  ⟨4549241,4775503⟩,
  ⟨4549003,4775275⟩,
  ⟨4548764,4775046⟩,
  ⟨4548525,4774818⟩,
  ⟨4548287,4774590⟩,
  ⟨4548048,4774362⟩,
  ⟨4547810,4774134⟩,
  ⟨4547572,4773906⟩,
  ⟨4547334,4773679⟩,
  ⟨4547096,4773451⟩,
  ⟨4546859,4773224⟩,
  ⟨4546621,4772997⟩,
  ⟨4546384,4772769⟩,
  ⟨4546146,4772542⟩,
  ⟨4545909,4772315⟩,
  ⟨4545672,4772089⟩,
  ⟨4545435,4771862⟩,
  ⟨4545198,4771635⟩,
  ⟨4544961,4771409⟩,
  ⟨4544725,4771183⟩,
  ⟨4544488,4770956⟩,
  ⟨4544252,4770730⟩,
  ⟨4544016,4770504⟩,
  ⟨4543780,4770278⟩,
  ⟨4543544,4770053⟩,
  ⟨4543308,4769827⟩,
  ⟨4543072,4769601⟩,
  ⟨4542836,4769376⟩,
  ⟨4542601,4769151⟩,
  ⟨4542365,4768926⟩,
  ⟨4542130,4768700⟩
]

theorem screenB570600Block01760_01792 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01760 screenB570600Boundary01792 screenB570600Rows01760_01792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 1760 screenB570600Rows01760_01792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows01792_01824 : List CellEndpoint := [
  ⟨4541895,4768476⟩,
  ⟨4541660,4768251⟩,
  ⟨4541425,4768026⟩,
  ⟨4541190,4767801⟩,
  ⟨4540956,4767577⟩,
  ⟨4540721,4767353⟩,
  ⟨4540487,4767128⟩,
  ⟨4540252,4766904⟩,
  ⟨4540018,4766680⟩,
  ⟨4539784,4766456⟩,
  ⟨4539550,4766232⟩,
  ⟨4539316,4766009⟩,
  ⟨4539082,4765785⟩,
  ⟨4538849,4765562⟩,
  ⟨4538615,4765338⟩,
  ⟨4538382,4765115⟩,
  ⟨4538149,4764892⟩,
  ⟨4537916,4764669⟩,
  ⟨4537683,4764446⟩,
  ⟨4537450,4764223⟩,
  ⟨4537217,4764001⟩,
  ⟨4536984,4763778⟩,
  ⟨4536752,4763556⟩,
  ⟨4536519,4763334⟩,
  ⟨4536287,4763111⟩,
  ⟨4536055,4762889⟩,
  ⟨4535823,4762667⟩,
  ⟨4535591,4762445⟩,
  ⟨4535359,4762224⟩,
  ⟨4535127,4762002⟩,
  ⟨4534895,4761780⟩,
  ⟨4534664,4761559⟩
]

theorem screenB570600Block01792_01824 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01792 screenB570600Boundary01824 screenB570600Rows01792_01824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 1792 screenB570600Rows01792_01824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows01824_01856 : List CellEndpoint := [
  ⟨4534433,4761338⟩,
  ⟨4534201,4761117⟩,
  ⟨4533970,4760895⟩,
  ⟨4533739,4760675⟩,
  ⟨4533508,4760454⟩,
  ⟨4533277,4760233⟩,
  ⟨4533047,4760012⟩,
  ⟨4532816,4759792⟩,
  ⟨4532586,4759571⟩,
  ⟨4532355,4759351⟩,
  ⟨4532125,4759131⟩,
  ⟨4531895,4758911⟩,
  ⟨4531665,4758691⟩,
  ⟨4531435,4758471⟩,
  ⟨4531205,4758251⟩,
  ⟨4530976,4758032⟩,
  ⟨4530746,4757812⟩,
  ⟨4530517,4757593⟩,
  ⟨4530287,4757373⟩,
  ⟨4530058,4757154⟩,
  ⟨4529829,4756935⟩,
  ⟨4529600,4756716⟩,
  ⟨4529371,4756497⟩,
  ⟨4529142,4756278⟩,
  ⟨4528914,4756060⟩,
  ⟨4528685,4755841⟩,
  ⟨4528457,4755623⟩,
  ⟨4528229,4755404⟩,
  ⟨4528000,4755186⟩,
  ⟨4527772,4754968⟩,
  ⟨4527544,4754750⟩,
  ⟨4527317,4754532⟩
]

theorem screenB570600Block01824_01856 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01824 screenB570600Boundary01856 screenB570600Rows01824_01856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 1824 screenB570600Rows01824_01856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows01856_01888 : List CellEndpoint := [
  ⟨4527089,4754314⟩,
  ⟨4526861,4754097⟩,
  ⟨4526634,4753879⟩,
  ⟨4526406,4753662⟩,
  ⟨4526179,4753444⟩,
  ⟨4525952,4753227⟩,
  ⟨4525725,4753010⟩,
  ⟨4525498,4752793⟩,
  ⟨4525271,4752576⟩,
  ⟨4525044,4752359⟩,
  ⟨4524818,4752143⟩,
  ⟨4524591,4751926⟩,
  ⟨4524365,4751709⟩,
  ⟨4524138,4751493⟩,
  ⟨4523912,4751277⟩,
  ⟨4523686,4751061⟩,
  ⟨4523460,4750845⟩,
  ⟨4523234,4750629⟩,
  ⟨4523009,4750413⟩,
  ⟨4522783,4750197⟩,
  ⟨4522557,4749981⟩,
  ⟨4522332,4749766⟩,
  ⟨4522107,4749550⟩,
  ⟨4521882,4749335⟩,
  ⟨4521657,4749120⟩,
  ⟨4521432,4748905⟩,
  ⟨4521207,4748690⟩,
  ⟨4520982,4748475⟩,
  ⟨4520757,4748260⟩,
  ⟨4520533,4748045⟩,
  ⟨4520308,4747831⟩,
  ⟨4520084,4747616⟩
]

theorem screenB570600Block01856_01888 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01856 screenB570600Boundary01888 screenB570600Rows01856_01888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 1856 screenB570600Rows01856_01888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows01888_01920 : List CellEndpoint := [
  ⟨4519860,4747402⟩,
  ⟨4519636,4747188⟩,
  ⟨4519412,4746973⟩,
  ⟨4519188,4746759⟩,
  ⟨4518964,4746545⟩,
  ⟨4518740,4746331⟩,
  ⟨4518517,4746118⟩,
  ⟨4518293,4745904⟩,
  ⟨4518070,4745691⟩,
  ⟨4517847,4745477⟩,
  ⟨4517624,4745264⟩,
  ⟨4517401,4745051⟩,
  ⟨4517178,4744837⟩,
  ⟨4516955,4744624⟩,
  ⟨4516732,4744411⟩,
  ⟨4516510,4744199⟩,
  ⟨4516287,4743986⟩,
  ⟨4516065,4743773⟩,
  ⟨4515843,4743561⟩,
  ⟨4515620,4743348⟩,
  ⟨4515398,4743136⟩,
  ⟨4515176,4742924⟩,
  ⟨4514955,4742712⟩,
  ⟨4514733,4742500⟩,
  ⟨4514511,4742288⟩,
  ⟨4514290,4742076⟩,
  ⟨4514068,4741864⟩,
  ⟨4513847,4741653⟩,
  ⟨4513626,4741441⟩,
  ⟨4513405,4741230⟩,
  ⟨4513184,4741019⟩,
  ⟨4512963,4740807⟩
]

theorem screenB570600Block01888_01920 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01888 screenB570600Boundary01920 screenB570600Rows01888_01920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 1888 screenB570600Rows01888_01920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows01920_01952 : List CellEndpoint := [
  ⟨4512742,4740596⟩,
  ⟨4512521,4740385⟩,
  ⟨4512301,4740174⟩,
  ⟨4512080,4739964⟩,
  ⟨4511860,4739753⟩,
  ⟨4511640,4739542⟩,
  ⟨4511419,4739332⟩,
  ⟨4511199,4739122⟩,
  ⟨4510979,4738911⟩,
  ⟨4510759,4738701⟩,
  ⟨4510540,4738491⟩,
  ⟨4510320,4738281⟩,
  ⟨4510101,4738071⟩,
  ⟨4509881,4737861⟩,
  ⟨4509662,4737652⟩,
  ⟨4509443,4737442⟩,
  ⟨4509223,4737233⟩,
  ⟨4509004,4737023⟩,
  ⟨4508786,4736814⟩,
  ⟨4508567,4736605⟩,
  ⟨4508348,4736396⟩,
  ⟨4508129,4736187⟩,
  ⟨4507911,4735978⟩,
  ⟨4507692,4735769⟩,
  ⟨4507474,4735560⟩,
  ⟨4507256,4735352⟩,
  ⟨4507038,4735143⟩,
  ⟨4506820,4734935⟩,
  ⟨4506602,4734727⟩,
  ⟨4506384,4734518⟩,
  ⟨4506167,4734310⟩,
  ⟨4505949,4734102⟩
]

theorem screenB570600Block01920_01952 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01920 screenB570600Boundary01952 screenB570600Rows01920_01952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 1920 screenB570600Rows01920_01952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows01952_01984 : List CellEndpoint := [
  ⟨4505731,4733894⟩,
  ⟨4505514,4733687⟩,
  ⟨4505297,4733479⟩,
  ⟨4505080,4733271⟩,
  ⟨4504863,4733064⟩,
  ⟨4504646,4732856⟩,
  ⟨4504429,4732649⟩,
  ⟨4504212,4732442⟩,
  ⟨4503995,4732235⟩,
  ⟨4503779,4732028⟩,
  ⟨4503562,4731821⟩,
  ⟨4503346,4731614⟩,
  ⟨4503130,4731407⟩,
  ⟨4502913,4731201⟩,
  ⟨4502697,4730994⟩,
  ⟨4502481,4730788⟩,
  ⟨4502266,4730581⟩,
  ⟨4502050,4730375⟩,
  ⟨4501834,4730169⟩,
  ⟨4501619,4729963⟩,
  ⟨4501403,4729757⟩,
  ⟨4501188,4729551⟩,
  ⟨4500972,4729345⟩,
  ⟨4500757,4729140⟩,
  ⟨4500542,4728934⟩,
  ⟨4500327,4728729⟩,
  ⟨4500112,4728523⟩,
  ⟨4499898,4728318⟩,
  ⟨4499683,4728113⟩,
  ⟨4499468,4727908⟩,
  ⟨4499254,4727703⟩,
  ⟨4499039,4727498⟩
]

theorem screenB570600Block01952_01984 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01952 screenB570600Boundary01984 screenB570600Rows01952_01984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 1952 screenB570600Rows01952_01984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows01984_02016 : List CellEndpoint := [
  ⟨4498825,4727293⟩,
  ⟨4498611,4727088⟩,
  ⟨4498397,4726884⟩,
  ⟨4498183,4726679⟩,
  ⟨4497969,4726475⟩,
  ⟨4497755,4726270⟩,
  ⟨4497542,4726066⟩,
  ⟨4497328,4725862⟩,
  ⟨4497114,4725658⟩,
  ⟨4496901,4725454⟩,
  ⟨4496688,4725250⟩,
  ⟨4496475,4725046⟩,
  ⟨4496262,4724843⟩,
  ⟨4496049,4724639⟩,
  ⟨4495836,4724436⟩,
  ⟨4495623,4724232⟩,
  ⟨4495410,4724029⟩,
  ⟨4495197,4723826⟩,
  ⟨4494985,4723623⟩,
  ⟨4494773,4723419⟩,
  ⟨4494560,4723217⟩,
  ⟨4494348,4723014⟩,
  ⟨4494136,4722811⟩,
  ⟨4493924,4722608⟩,
  ⟨4493712,4722406⟩,
  ⟨4493500,4722203⟩,
  ⟨4493288,4722001⟩,
  ⟨4493077,4721799⟩,
  ⟨4492865,4721596⟩,
  ⟨4492654,4721394⟩,
  ⟨4492442,4721192⟩,
  ⟨4492231,4720991⟩
]

theorem screenB570600Block01984_02016 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01984 screenB570600Boundary02016 screenB570600Rows01984_02016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 1984 screenB570600Rows01984_02016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows02016_02048 : List CellEndpoint := [
  ⟨4492020,4720789⟩,
  ⟨4491809,4720587⟩,
  ⟨4491598,4720385⟩,
  ⟨4491387,4720184⟩,
  ⟨4491176,4719982⟩,
  ⟨4490965,4719781⟩,
  ⟨4490755,4719580⟩,
  ⟨4490544,4719379⟩,
  ⟨4490334,4719177⟩,
  ⟨4490124,4718976⟩,
  ⟨4489913,4718776⟩,
  ⟨4489703,4718575⟩,
  ⟨4489493,4718374⟩,
  ⟨4489283,4718173⟩,
  ⟨4489073,4717973⟩,
  ⟨4488864,4717772⟩,
  ⟨4488654,4717572⟩,
  ⟨4488444,4717372⟩,
  ⟨4488235,4717172⟩,
  ⟨4488026,4716972⟩,
  ⟨4487816,4716772⟩,
  ⟨4487607,4716572⟩,
  ⟨4487398,4716372⟩,
  ⟨4487189,4716172⟩,
  ⟨4486980,4715973⟩,
  ⟨4486771,4715773⟩,
  ⟨4486563,4715574⟩,
  ⟨4486354,4715374⟩,
  ⟨4486145,4715175⟩,
  ⟨4485937,4714976⟩,
  ⟨4485729,4714777⟩,
  ⟨4485520,4714578⟩
]

theorem screenB570600Block02016_02048 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02016 screenB570600Boundary02048 screenB570600Rows02016_02048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 2016 screenB570600Rows02016_02048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows01024_01088 : List CellEndpoint := screenB570600Rows01024_01056++screenB570600Rows01056_01088
theorem screenB570600Block01024_01088 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01024 screenB570600Boundary01088 screenB570600Rows01024_01088 :=
  screenB570600Block01024_01056.append screenB570600Block01056_01088

def screenB570600Rows01088_01152 : List CellEndpoint := screenB570600Rows01088_01120++screenB570600Rows01120_01152
theorem screenB570600Block01088_01152 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01088 screenB570600Boundary01152 screenB570600Rows01088_01152 :=
  screenB570600Block01088_01120.append screenB570600Block01120_01152

def screenB570600Rows01024_01152 : List CellEndpoint := screenB570600Rows01024_01088++screenB570600Rows01088_01152
theorem screenB570600Block01024_01152 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01024 screenB570600Boundary01152 screenB570600Rows01024_01152 :=
  screenB570600Block01024_01088.append screenB570600Block01088_01152

def screenB570600Rows01152_01216 : List CellEndpoint := screenB570600Rows01152_01184++screenB570600Rows01184_01216
theorem screenB570600Block01152_01216 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01152 screenB570600Boundary01216 screenB570600Rows01152_01216 :=
  screenB570600Block01152_01184.append screenB570600Block01184_01216

def screenB570600Rows01216_01280 : List CellEndpoint := screenB570600Rows01216_01248++screenB570600Rows01248_01280
theorem screenB570600Block01216_01280 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01216 screenB570600Boundary01280 screenB570600Rows01216_01280 :=
  screenB570600Block01216_01248.append screenB570600Block01248_01280

def screenB570600Rows01152_01280 : List CellEndpoint := screenB570600Rows01152_01216++screenB570600Rows01216_01280
theorem screenB570600Block01152_01280 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01152 screenB570600Boundary01280 screenB570600Rows01152_01280 :=
  screenB570600Block01152_01216.append screenB570600Block01216_01280

def screenB570600Rows01024_01280 : List CellEndpoint := screenB570600Rows01024_01152++screenB570600Rows01152_01280
theorem screenB570600Block01024_01280 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01024 screenB570600Boundary01280 screenB570600Rows01024_01280 :=
  screenB570600Block01024_01152.append screenB570600Block01152_01280

def screenB570600Rows01280_01344 : List CellEndpoint := screenB570600Rows01280_01312++screenB570600Rows01312_01344
theorem screenB570600Block01280_01344 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01280 screenB570600Boundary01344 screenB570600Rows01280_01344 :=
  screenB570600Block01280_01312.append screenB570600Block01312_01344

def screenB570600Rows01344_01408 : List CellEndpoint := screenB570600Rows01344_01376++screenB570600Rows01376_01408
theorem screenB570600Block01344_01408 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01344 screenB570600Boundary01408 screenB570600Rows01344_01408 :=
  screenB570600Block01344_01376.append screenB570600Block01376_01408

def screenB570600Rows01280_01408 : List CellEndpoint := screenB570600Rows01280_01344++screenB570600Rows01344_01408
theorem screenB570600Block01280_01408 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01280 screenB570600Boundary01408 screenB570600Rows01280_01408 :=
  screenB570600Block01280_01344.append screenB570600Block01344_01408

def screenB570600Rows01408_01472 : List CellEndpoint := screenB570600Rows01408_01440++screenB570600Rows01440_01472
theorem screenB570600Block01408_01472 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01408 screenB570600Boundary01472 screenB570600Rows01408_01472 :=
  screenB570600Block01408_01440.append screenB570600Block01440_01472

def screenB570600Rows01472_01536 : List CellEndpoint := screenB570600Rows01472_01504++screenB570600Rows01504_01536
theorem screenB570600Block01472_01536 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01472 screenB570600Boundary01536 screenB570600Rows01472_01536 :=
  screenB570600Block01472_01504.append screenB570600Block01504_01536

def screenB570600Rows01408_01536 : List CellEndpoint := screenB570600Rows01408_01472++screenB570600Rows01472_01536
theorem screenB570600Block01408_01536 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01408 screenB570600Boundary01536 screenB570600Rows01408_01536 :=
  screenB570600Block01408_01472.append screenB570600Block01472_01536

def screenB570600Rows01280_01536 : List CellEndpoint := screenB570600Rows01280_01408++screenB570600Rows01408_01536
theorem screenB570600Block01280_01536 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01280 screenB570600Boundary01536 screenB570600Rows01280_01536 :=
  screenB570600Block01280_01408.append screenB570600Block01408_01536

def screenB570600Rows01024_01536 : List CellEndpoint := screenB570600Rows01024_01280++screenB570600Rows01280_01536
theorem screenB570600Block01024_01536 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01024 screenB570600Boundary01536 screenB570600Rows01024_01536 :=
  screenB570600Block01024_01280.append screenB570600Block01280_01536

def screenB570600Rows01536_01600 : List CellEndpoint := screenB570600Rows01536_01568++screenB570600Rows01568_01600
theorem screenB570600Block01536_01600 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01536 screenB570600Boundary01600 screenB570600Rows01536_01600 :=
  screenB570600Block01536_01568.append screenB570600Block01568_01600

def screenB570600Rows01600_01664 : List CellEndpoint := screenB570600Rows01600_01632++screenB570600Rows01632_01664
theorem screenB570600Block01600_01664 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01600 screenB570600Boundary01664 screenB570600Rows01600_01664 :=
  screenB570600Block01600_01632.append screenB570600Block01632_01664

def screenB570600Rows01536_01664 : List CellEndpoint := screenB570600Rows01536_01600++screenB570600Rows01600_01664
theorem screenB570600Block01536_01664 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01536 screenB570600Boundary01664 screenB570600Rows01536_01664 :=
  screenB570600Block01536_01600.append screenB570600Block01600_01664

def screenB570600Rows01664_01728 : List CellEndpoint := screenB570600Rows01664_01696++screenB570600Rows01696_01728
theorem screenB570600Block01664_01728 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01664 screenB570600Boundary01728 screenB570600Rows01664_01728 :=
  screenB570600Block01664_01696.append screenB570600Block01696_01728

def screenB570600Rows01728_01792 : List CellEndpoint := screenB570600Rows01728_01760++screenB570600Rows01760_01792
theorem screenB570600Block01728_01792 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01728 screenB570600Boundary01792 screenB570600Rows01728_01792 :=
  screenB570600Block01728_01760.append screenB570600Block01760_01792

def screenB570600Rows01664_01792 : List CellEndpoint := screenB570600Rows01664_01728++screenB570600Rows01728_01792
theorem screenB570600Block01664_01792 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01664 screenB570600Boundary01792 screenB570600Rows01664_01792 :=
  screenB570600Block01664_01728.append screenB570600Block01728_01792

def screenB570600Rows01536_01792 : List CellEndpoint := screenB570600Rows01536_01664++screenB570600Rows01664_01792
theorem screenB570600Block01536_01792 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01536 screenB570600Boundary01792 screenB570600Rows01536_01792 :=
  screenB570600Block01536_01664.append screenB570600Block01664_01792

def screenB570600Rows01792_01856 : List CellEndpoint := screenB570600Rows01792_01824++screenB570600Rows01824_01856
theorem screenB570600Block01792_01856 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01792 screenB570600Boundary01856 screenB570600Rows01792_01856 :=
  screenB570600Block01792_01824.append screenB570600Block01824_01856

def screenB570600Rows01856_01920 : List CellEndpoint := screenB570600Rows01856_01888++screenB570600Rows01888_01920
theorem screenB570600Block01856_01920 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01856 screenB570600Boundary01920 screenB570600Rows01856_01920 :=
  screenB570600Block01856_01888.append screenB570600Block01888_01920

def screenB570600Rows01792_01920 : List CellEndpoint := screenB570600Rows01792_01856++screenB570600Rows01856_01920
theorem screenB570600Block01792_01920 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01792 screenB570600Boundary01920 screenB570600Rows01792_01920 :=
  screenB570600Block01792_01856.append screenB570600Block01856_01920

def screenB570600Rows01920_01984 : List CellEndpoint := screenB570600Rows01920_01952++screenB570600Rows01952_01984
theorem screenB570600Block01920_01984 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01920 screenB570600Boundary01984 screenB570600Rows01920_01984 :=
  screenB570600Block01920_01952.append screenB570600Block01952_01984

def screenB570600Rows01984_02048 : List CellEndpoint := screenB570600Rows01984_02016++screenB570600Rows02016_02048
theorem screenB570600Block01984_02048 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01984 screenB570600Boundary02048 screenB570600Rows01984_02048 :=
  screenB570600Block01984_02016.append screenB570600Block02016_02048

def screenB570600Rows01920_02048 : List CellEndpoint := screenB570600Rows01920_01984++screenB570600Rows01984_02048
theorem screenB570600Block01920_02048 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01920 screenB570600Boundary02048 screenB570600Rows01920_02048 :=
  screenB570600Block01920_01984.append screenB570600Block01984_02048

def screenB570600Rows01792_02048 : List CellEndpoint := screenB570600Rows01792_01920++screenB570600Rows01920_02048
theorem screenB570600Block01792_02048 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01792 screenB570600Boundary02048 screenB570600Rows01792_02048 :=
  screenB570600Block01792_01920.append screenB570600Block01920_02048

def screenB570600Rows01536_02048 : List CellEndpoint := screenB570600Rows01536_01792++screenB570600Rows01792_02048
theorem screenB570600Block01536_02048 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01536 screenB570600Boundary02048 screenB570600Rows01536_02048 :=
  screenB570600Block01536_01792.append screenB570600Block01792_02048

def screenB570600Rows01024_02048 : List CellEndpoint := screenB570600Rows01024_01536++screenB570600Rows01536_02048
theorem screenB570600Block01024_02048 : GridCertificateBlock screenB570600Parameters screenB570600Boundary01024 screenB570600Boundary02048 screenB570600Rows01024_02048 :=
  screenB570600Block01024_01536.append screenB570600Block01536_02048

end V8.RealModel.ScreenGrid
