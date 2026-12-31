import V8Math.ScreenA537900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA537900Rows01024_01056 : List CellEndpoint := [
  ⟨4760226,4977738⟩,
  ⟨4759833,4977360⟩,
  ⟨4759439,4976982⟩,
  ⟨4759046,4976605⟩,
  ⟨4758654,4976228⟩,
  ⟨4758262,4975851⟩,
  ⟨4757870,4975475⟩,
  ⟨4757478,4975099⟩,
  ⟨4757087,4974724⟩,
  ⟨4756696,4974348⟩,
  ⟨4756306,4973973⟩,
  ⟨4755916,4973599⟩,
  ⟨4755526,4973225⟩,
  ⟨4755137,4972851⟩,
  ⟨4754747,4972477⟩,
  ⟨4754359,4972104⟩,
  ⟨4753970,4971731⟩,
  ⟨4753582,4971358⟩,
  ⟨4753195,4970986⟩,
  ⟨4752807,4970614⟩,
  ⟨4752420,4970243⟩,
  ⟨4752034,4969871⟩,
  ⟨4751647,4969500⟩,
  ⟨4751261,4969130⟩,
  ⟨4750876,4968760⟩,
  ⟨4750490,4968390⟩,
  ⟨4750105,4968020⟩,
  ⟨4749721,4967651⟩,
  ⟨4749336,4967282⟩,
  ⟨4748952,4966913⟩,
  ⟨4748569,4966545⟩,
  ⟨4748185,4966177⟩
]

theorem screenA537900Block01024_01056 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01024 screenA537900Boundary01056 screenA537900Rows01024_01056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 1024 screenA537900Rows01024_01056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows01056_01088 : List CellEndpoint := [
  ⟨4747802,4965809⟩,
  ⟨4747420,4965442⟩,
  ⟨4747038,4965075⟩,
  ⟨4746656,4964708⟩,
  ⟨4746274,4964342⟩,
  ⟨4745893,4963976⟩,
  ⟨4745512,4963610⟩,
  ⟨4745131,4963244⟩,
  ⟨4744751,4962879⟩,
  ⟨4744371,4962514⟩,
  ⟨4743991,4962150⟩,
  ⟨4743612,4961786⟩,
  ⟨4743233,4961422⟩,
  ⟨4742854,4961058⟩,
  ⟨4742476,4960695⟩,
  ⟨4742098,4960332⟩,
  ⟨4741720,4959970⟩,
  ⟨4741343,4959608⟩,
  ⟨4740965,4959246⟩,
  ⟨4740589,4958884⟩,
  ⟨4740212,4958523⟩,
  ⟨4739836,4958162⟩,
  ⟨4739460,4957801⟩,
  ⟨4739085,4957441⟩,
  ⟨4738710,4957080⟩,
  ⟨4738335,4956721⟩,
  ⟨4737961,4956361⟩,
  ⟨4737586,4956002⟩,
  ⟨4737213,4955643⟩,
  ⟨4736839,4955285⟩,
  ⟨4736466,4954926⟩,
  ⟨4736093,4954568⟩
]

theorem screenA537900Block01056_01088 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01056 screenA537900Boundary01088 screenA537900Rows01056_01088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 1056 screenA537900Rows01056_01088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows01088_01120 : List CellEndpoint := [
  ⟨4735720,4954211⟩,
  ⟨4735348,4953853⟩,
  ⟨4734976,4953496⟩,
  ⟨4734604,4953140⟩,
  ⟨4734233,4952783⟩,
  ⟨4733862,4952427⟩,
  ⟨4733491,4952071⟩,
  ⟨4733121,4951716⟩,
  ⟨4732751,4951361⟩,
  ⟨4732381,4951006⟩,
  ⟨4732012,4950651⟩,
  ⟨4731643,4950297⟩,
  ⟨4731274,4949943⟩,
  ⟨4730905,4949589⟩,
  ⟨4730537,4949236⟩,
  ⟨4730169,4948883⟩,
  ⟨4729801,4948530⟩,
  ⟨4729434,4948177⟩,
  ⟨4729067,4947825⟩,
  ⟨4728700,4947473⟩,
  ⟨4728334,4947121⟩,
  ⟨4727968,4946770⟩,
  ⟨4727602,4946419⟩,
  ⟨4727237,4946068⟩,
  ⟨4726871,4945718⟩,
  ⟨4726507,4945368⟩,
  ⟨4726142,4945018⟩,
  ⟨4725778,4944668⟩,
  ⟨4725414,4944319⟩,
  ⟨4725050,4943970⟩,
  ⟨4724687,4943621⟩,
  ⟨4724324,4943273⟩
]

theorem screenA537900Block01088_01120 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01088 screenA537900Boundary01120 screenA537900Rows01088_01120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 1088 screenA537900Rows01088_01120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows01120_01152 : List CellEndpoint := [
  ⟨4723961,4942925⟩,
  ⟨4723598,4942577⟩,
  ⟨4723236,4942229⟩,
  ⟨4722874,4941882⟩,
  ⟨4722513,4941535⟩,
  ⟨4722151,4941188⟩,
  ⟨4721790,4940842⟩,
  ⟨4721430,4940496⟩,
  ⟨4721069,4940150⟩,
  ⟨4720709,4939804⟩,
  ⟨4720349,4939459⟩,
  ⟨4719990,4939114⟩,
  ⟨4719631,4938769⟩,
  ⟨4719272,4938425⟩,
  ⟨4718913,4938080⟩,
  ⟨4718555,4937737⟩,
  ⟨4718196,4937393⟩,
  ⟨4717839,4937050⟩,
  ⟨4717481,4936707⟩,
  ⟨4717124,4936364⟩,
  ⟨4716767,4936021⟩,
  ⟨4716410,4935679⟩,
  ⟨4716054,4935337⟩,
  ⟨4715698,4934996⟩,
  ⟨4715342,4934654⟩,
  ⟨4714987,4934313⟩,
  ⟨4714632,4933972⟩,
  ⟨4714277,4933632⟩,
  ⟨4713922,4933291⟩,
  ⟨4713568,4932951⟩,
  ⟨4713214,4932612⟩,
  ⟨4712860,4932272⟩
]

theorem screenA537900Block01120_01152 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01120 screenA537900Boundary01152 screenA537900Rows01120_01152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 1120 screenA537900Rows01120_01152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows01152_01184 : List CellEndpoint := [
  ⟨4712506,4931933⟩,
  ⟨4712153,4931594⟩,
  ⟨4711800,4931256⟩,
  ⟨4711447,4930917⟩,
  ⟨4711095,4930579⟩,
  ⟨4710743,4930241⟩,
  ⟨4710391,4929904⟩,
  ⟨4710040,4929567⟩,
  ⟨4709688,4929230⟩,
  ⟨4709337,4928893⟩,
  ⟨4708987,4928556⟩,
  ⟨4708636,4928220⟩,
  ⟨4708286,4927884⟩,
  ⟨4707936,4927548⟩,
  ⟨4707587,4927213⟩,
  ⟨4707237,4926878⟩,
  ⟨4706888,4926543⟩,
  ⟨4706540,4926208⟩,
  ⟨4706191,4925874⟩,
  ⟨4705843,4925540⟩,
  ⟨4705495,4925206⟩,
  ⟨4705147,4924873⟩,
  ⟨4704800,4924539⟩,
  ⟨4704453,4924206⟩,
  ⟨4704106,4923874⟩,
  ⟨4703759,4923541⟩,
  ⟨4703413,4923209⟩,
  ⟨4703067,4922877⟩,
  ⟨4702721,4922545⟩,
  ⟨4702376,4922214⟩,
  ⟨4702030,4921883⟩,
  ⟨4701685,4921552⟩
]

theorem screenA537900Block01152_01184 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01152 screenA537900Boundary01184 screenA537900Rows01152_01184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 1152 screenA537900Rows01152_01184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows01184_01216 : List CellEndpoint := [
  ⟨4701341,4921221⟩,
  ⟨4700996,4920891⟩,
  ⟨4700652,4920560⟩,
  ⟨4700308,4920231⟩,
  ⟨4699964,4919901⟩,
  ⟨4699621,4919572⟩,
  ⟨4699278,4919242⟩,
  ⟨4698935,4918914⟩,
  ⟨4698593,4918585⟩,
  ⟨4698250,4918257⟩,
  ⟨4697908,4917928⟩,
  ⟨4697566,4917601⟩,
  ⟨4697225,4917273⟩,
  ⟨4696884,4916946⟩,
  ⟨4696543,4916619⟩,
  ⟨4696202,4916292⟩,
  ⟨4695861,4915965⟩,
  ⟨4695521,4915639⟩,
  ⟨4695181,4915313⟩,
  ⟨4694841,4914987⟩,
  ⟨4694502,4914661⟩,
  ⟨4694163,4914336⟩,
  ⟨4693824,4914011⟩,
  ⟨4693485,4913686⟩,
  ⟨4693147,4913361⟩,
  ⟨4692809,4913037⟩,
  ⟨4692471,4912713⟩,
  ⟨4692133,4912389⟩,
  ⟨4691796,4912066⟩,
  ⟨4691459,4911742⟩,
  ⟨4691122,4911419⟩,
  ⟨4690785,4911096⟩
]

theorem screenA537900Block01184_01216 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01184 screenA537900Boundary01216 screenA537900Rows01184_01216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 1184 screenA537900Rows01184_01216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows01216_01248 : List CellEndpoint := [
  ⟨4690449,4910774⟩,
  ⟨4690113,4910451⟩,
  ⟨4689777,4910129⟩,
  ⟨4689441,4909807⟩,
  ⟨4689106,4909486⟩,
  ⟨4688771,4909164⟩,
  ⟨4688436,4908843⟩,
  ⟨4688101,4908522⟩,
  ⟨4687767,4908202⟩,
  ⟨4687433,4907881⟩,
  ⟨4687099,4907561⟩,
  ⟨4686766,4907241⟩,
  ⟨4686432,4906921⟩,
  ⟨4686099,4906602⟩,
  ⟨4685766,4906283⟩,
  ⟨4685434,4905964⟩,
  ⟨4685101,4905645⟩,
  ⟨4684769,4905327⟩,
  ⟨4684437,4905008⟩,
  ⟨4684106,4904690⟩,
  ⟨4683774,4904373⟩,
  ⟨4683443,4904055⟩,
  ⟨4683112,4903738⟩,
  ⟨4682782,4903421⟩,
  ⟨4682451,4903104⟩,
  ⟨4682121,4902787⟩,
  ⟨4681791,4902471⟩,
  ⟨4681462,4902155⟩,
  ⟨4681132,4901839⟩,
  ⟨4680803,4901523⟩,
  ⟨4680474,4901208⟩,
  ⟨4680146,4900893⟩
]

theorem screenA537900Block01216_01248 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01216 screenA537900Boundary01248 screenA537900Rows01216_01248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 1216 screenA537900Rows01216_01248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows01248_01280 : List CellEndpoint := [
  ⟨4679817,4900578⟩,
  ⟨4679489,4900263⟩,
  ⟨4679161,4899949⟩,
  ⟨4678833,4899634⟩,
  ⟨4678506,4899320⟩,
  ⟨4678179,4899007⟩,
  ⟨4677852,4898693⟩,
  ⟨4677525,4898380⟩,
  ⟨4677198,4898067⟩,
  ⟨4676872,4897754⟩,
  ⟨4676546,4897441⟩,
  ⟨4676220,4897129⟩,
  ⟨4675895,4896817⟩,
  ⟨4675569,4896505⟩,
  ⟨4675244,4896193⟩,
  ⟨4674920,4895882⟩,
  ⟨4674595,4895570⟩,
  ⟨4674271,4895259⟩,
  ⟨4673946,4894949⟩,
  ⟨4673623,4894638⟩,
  ⟨4673299,4894328⟩,
  ⟨4672975,4894018⟩,
  ⟨4672652,4893708⟩,
  ⟨4672329,4893398⟩,
  ⟨4672007,4893089⟩,
  ⟨4671684,4892779⟩,
  ⟨4671362,4892470⟩,
  ⟨4671040,4892162⟩,
  ⟨4670718,4891853⟩,
  ⟨4670396,4891545⟩,
  ⟨4670075,4891237⟩,
  ⟨4669754,4890929⟩
]

theorem screenA537900Block01248_01280 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01248 screenA537900Boundary01280 screenA537900Rows01248_01280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 1248 screenA537900Rows01248_01280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows01280_01312 : List CellEndpoint := [
  ⟨4669433,4890621⟩,
  ⟨4669112,4890314⟩,
  ⟨4668792,4890007⟩,
  ⟨4668472,4889700⟩,
  ⟨4668152,4889393⟩,
  ⟨4667832,4889086⟩,
  ⟨4667513,4888780⟩,
  ⟨4667193,4888474⟩,
  ⟨4666874,4888168⟩,
  ⟨4666555,4887862⟩,
  ⟨4666237,4887557⟩,
  ⟨4665918,4887252⟩,
  ⟨4665600,4886947⟩,
  ⟨4665282,4886642⟩,
  ⟨4664965,4886337⟩,
  ⟨4664647,4886033⟩,
  ⟨4664330,4885729⟩,
  ⟨4664013,4885425⟩,
  ⟨4663696,4885121⟩,
  ⟨4663380,4884818⟩,
  ⟨4663063,4884515⟩,
  ⟨4662747,4884211⟩,
  ⟨4662431,4883909⟩,
  ⟨4662116,4883606⟩,
  ⟨4661800,4883304⟩,
  ⟨4661485,4883001⟩,
  ⟨4661170,4882699⟩,
  ⟨4660855,4882398⟩,
  ⟨4660541,4882096⟩,
  ⟨4660226,4881795⟩,
  ⟨4659912,4881494⟩,
  ⟨4659598,4881193⟩
]

theorem screenA537900Block01280_01312 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01280 screenA537900Boundary01312 screenA537900Rows01280_01312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 1280 screenA537900Rows01280_01312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows01312_01344 : List CellEndpoint := [
  ⟨4659284,4880892⟩,
  ⟨4658971,4880592⟩,
  ⟨4658658,4880291⟩,
  ⟨4658345,4879991⟩,
  ⟨4658032,4879691⟩,
  ⟨4657719,4879392⟩,
  ⟨4657407,4879092⟩,
  ⟨4657095,4878793⟩,
  ⟨4656783,4878494⟩,
  ⟨4656471,4878195⟩,
  ⟨4656160,4877897⟩,
  ⟨4655848,4877598⟩,
  ⟨4655537,4877300⟩,
  ⟨4655226,4877002⟩,
  ⟨4654916,4876705⟩,
  ⟨4654605,4876407⟩,
  ⟨4654295,4876110⟩,
  ⟨4653985,4875812⟩,
  ⟨4653675,4875516⟩,
  ⟨4653366,4875219⟩,
  ⟨4653056,4874922⟩,
  ⟨4652747,4874626⟩,
  ⟨4652438,4874330⟩,
  ⟨4652130,4874034⟩,
  ⟨4651821,4873738⟩,
  ⟨4651513,4873443⟩,
  ⟨4651205,4873148⟩,
  ⟨4650897,4872852⟩,
  ⟨4650589,4872558⟩,
  ⟨4650282,4872263⟩,
  ⟨4649974,4871968⟩,
  ⟨4649667,4871674⟩
]

theorem screenA537900Block01312_01344 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01312 screenA537900Boundary01344 screenA537900Rows01312_01344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 1312 screenA537900Rows01312_01344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows01344_01376 : List CellEndpoint := [
  ⟨4649361,4871380⟩,
  ⟨4649054,4871086⟩,
  ⟨4648748,4870793⟩,
  ⟨4648441,4870499⟩,
  ⟨4648135,4870206⟩,
  ⟨4647830,4869913⟩,
  ⟨4647524,4869620⟩,
  ⟨4647219,4869327⟩,
  ⟨4646913,4869035⟩,
  ⟨4646609,4868743⟩,
  ⟨4646304,4868451⟩,
  ⟨4645999,4868159⟩,
  ⟨4645695,4867867⟩,
  ⟨4645391,4867576⟩,
  ⟨4645087,4867284⟩,
  ⟨4644783,4866993⟩,
  ⟨4644480,4866702⟩,
  ⟨4644176,4866412⟩,
  ⟨4643873,4866121⟩,
  ⟨4643570,4865831⟩,
  ⟨4643268,4865541⟩,
  ⟨4642965,4865251⟩,
  ⟨4642663,4864961⟩,
  ⟨4642361,4864672⟩,
  ⟨4642059,4864383⟩,
  ⟨4641757,4864093⟩,
  ⟨4641456,4863805⟩,
  ⟨4641154,4863516⟩,
  ⟨4640853,4863227⟩,
  ⟨4640553,4862939⟩,
  ⟨4640252,4862651⟩,
  ⟨4639951,4862363⟩
]

theorem screenA537900Block01344_01376 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01344 screenA537900Boundary01376 screenA537900Rows01344_01376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 1344 screenA537900Rows01344_01376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows01376_01408 : List CellEndpoint := [
  ⟨4639651,4862075⟩,
  ⟨4639351,4861788⟩,
  ⟨4639051,4861500⟩,
  ⟨4638752,4861213⟩,
  ⟨4638452,4860926⟩,
  ⟨4638153,4860640⟩,
  ⟨4637854,4860353⟩,
  ⟨4637555,4860067⟩,
  ⟨4637256,4859780⟩,
  ⟨4636958,4859494⟩,
  ⟨4636659,4859209⟩,
  ⟨4636361,4858923⟩,
  ⟨4636063,4858637⟩,
  ⟨4635766,4858352⟩,
  ⟨4635468,4858067⟩,
  ⟨4635171,4857782⟩,
  ⟨4634874,4857498⟩,
  ⟨4634577,4857213⟩,
  ⟨4634280,4856929⟩,
  ⟨4633984,4856645⟩,
  ⟨4633687,4856361⟩,
  ⟨4633391,4856077⟩,
  ⟨4633095,4855794⟩,
  ⟨4632800,4855510⟩,
  ⟨4632504,4855227⟩,
  ⟨4632209,4854944⟩,
  ⟨4631913,4854661⟩,
  ⟨4631619,4854379⟩,
  ⟨4631324,4854096⟩,
  ⟨4631029,4853814⟩,
  ⟨4630735,4853532⟩,
  ⟨4630441,4853250⟩
]

theorem screenA537900Block01376_01408 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01376 screenA537900Boundary01408 screenA537900Rows01376_01408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 1376 screenA537900Rows01376_01408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows01408_01440 : List CellEndpoint := [
  ⟨4630147,4852968⟩,
  ⟨4629853,4852687⟩,
  ⟨4629559,4852406⟩,
  ⟨4629266,4852124⟩,
  ⟨4628972,4851843⟩,
  ⟨4628679,4851563⟩,
  ⟨4628387,4851282⟩,
  ⟨4628094,4851002⟩,
  ⟨4627801,4850722⟩,
  ⟨4627509,4850441⟩,
  ⟨4627217,4850162⟩,
  ⟨4626925,4849882⟩,
  ⟨4626633,4849602⟩,
  ⟨4626342,4849323⟩,
  ⟨4626050,4849044⟩,
  ⟨4625759,4848765⟩,
  ⟨4625468,4848486⟩,
  ⟨4625178,4848208⟩,
  ⟨4624887,4847929⟩,
  ⟨4624597,4847651⟩,
  ⟨4624306,4847373⟩,
  ⟨4624016,4847095⟩,
  ⟨4623726,4846818⟩,
  ⟨4623437,4846540⟩,
  ⟨4623147,4846263⟩,
  ⟨4622858,4845986⟩,
  ⟨4622569,4845709⟩,
  ⟨4622280,4845432⟩,
  ⟨4621991,4845155⟩,
  ⟨4621703,4844879⟩,
  ⟨4621414,4844603⟩,
  ⟨4621126,4844327⟩
]

theorem screenA537900Block01408_01440 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01408 screenA537900Boundary01440 screenA537900Rows01408_01440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 1408 screenA537900Rows01408_01440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows01440_01472 : List CellEndpoint := [
  ⟨4620838,4844051⟩,
  ⟨4620550,4843775⟩,
  ⟨4620263,4843499⟩,
  ⟨4619975,4843224⟩,
  ⟨4619688,4842949⟩,
  ⟨4619401,4842674⟩,
  ⟨4619114,4842399⟩,
  ⟨4618827,4842124⟩,
  ⟨4618541,4841850⟩,
  ⟨4618254,4841576⟩,
  ⟨4617968,4841301⟩,
  ⟨4617682,4841028⟩,
  ⟨4617396,4840754⟩,
  ⟨4617111,4840480⟩,
  ⟨4616825,4840207⟩,
  ⟨4616540,4839933⟩,
  ⟨4616255,4839660⟩,
  ⟨4615970,4839387⟩,
  ⟨4615685,4839115⟩,
  ⟨4615400,4838842⟩,
  ⟨4615116,4838570⟩,
  ⟨4614832,4838297⟩,
  ⟨4614548,4838025⟩,
  ⟨4614264,4837754⟩,
  ⟨4613980,4837482⟩,
  ⟨4613697,4837210⟩,
  ⟨4613413,4836939⟩,
  ⟨4613130,4836668⟩,
  ⟨4612847,4836397⟩,
  ⟨4612565,4836126⟩,
  ⟨4612282,4835855⟩,
  ⟨4611999,4835585⟩
]

theorem screenA537900Block01440_01472 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01440 screenA537900Boundary01472 screenA537900Rows01440_01472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 1440 screenA537900Rows01440_01472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows01472_01504 : List CellEndpoint := [
  ⟨4611717,4835314⟩,
  ⟨4611435,4835044⟩,
  ⟨4611153,4834774⟩,
  ⟨4610871,4834504⟩,
  ⟨4610590,4834235⟩,
  ⟨4610308,4833965⟩,
  ⟨4610027,4833696⟩,
  ⟨4609746,4833427⟩,
  ⟨4609465,4833158⟩,
  ⟨4609185,4832889⟩,
  ⟨4608904,4832620⟩,
  ⟨4608624,4832352⟩,
  ⟨4608344,4832083⟩,
  ⟨4608064,4831815⟩,
  ⟨4607784,4831547⟩,
  ⟨4607504,4831279⟩,
  ⟨4607225,4831012⟩,
  ⟨4606945,4830744⟩,
  ⟨4606666,4830477⟩,
  ⟨4606387,4830210⟩,
  ⟨4606108,4829943⟩,
  ⟨4605830,4829676⟩,
  ⟨4605551,4829409⟩,
  ⟨4605273,4829143⟩,
  ⟨4604995,4828876⟩,
  ⟨4604717,4828610⟩,
  ⟨4604439,4828344⟩,
  ⟨4604162,4828078⟩,
  ⟨4603884,4827813⟩,
  ⟨4603607,4827547⟩,
  ⟨4603330,4827282⟩,
  ⟨4603053,4827017⟩
]

theorem screenA537900Block01472_01504 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01472 screenA537900Boundary01504 screenA537900Rows01472_01504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 1472 screenA537900Rows01472_01504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows01504_01536 : List CellEndpoint := [
  ⟨4602776,4826752⟩,
  ⟨4602500,4826487⟩,
  ⟨4602223,4826222⟩,
  ⟨4601947,4825957⟩,
  ⟨4601671,4825693⟩,
  ⟨4601395,4825429⟩,
  ⟨4601119,4825165⟩,
  ⟨4600844,4824901⟩,
  ⟨4600568,4824637⟩,
  ⟨4600293,4824374⟩,
  ⟨4600018,4824110⟩,
  ⟨4599743,4823847⟩,
  ⟨4599468,4823584⟩,
  ⟨4599194,4823321⟩,
  ⟨4598919,4823058⟩,
  ⟨4598645,4822796⟩,
  ⟨4598371,4822533⟩,
  ⟨4598097,4822271⟩,
  ⟨4597823,4822009⟩,
  ⟨4597550,4821747⟩,
  ⟨4597276,4821485⟩,
  ⟨4597003,4821223⟩,
  ⟨4596730,4820962⟩,
  ⟨4596457,4820700⟩,
  ⟨4596184,4820439⟩,
  ⟨4595912,4820178⟩,
  ⟨4595639,4819917⟩,
  ⟨4595367,4819657⟩,
  ⟨4595095,4819396⟩,
  ⟨4594823,4819136⟩,
  ⟨4594551,4818875⟩,
  ⟨4594279,4818615⟩
]

theorem screenA537900Block01504_01536 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01504 screenA537900Boundary01536 screenA537900Rows01504_01536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 1504 screenA537900Rows01504_01536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows01024_01088 : List CellEndpoint := screenA537900Rows01024_01056++screenA537900Rows01056_01088
theorem screenA537900Block01024_01088 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01024 screenA537900Boundary01088 screenA537900Rows01024_01088 :=
  screenA537900Block01024_01056.append screenA537900Block01056_01088

def screenA537900Rows01088_01152 : List CellEndpoint := screenA537900Rows01088_01120++screenA537900Rows01120_01152
theorem screenA537900Block01088_01152 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01088 screenA537900Boundary01152 screenA537900Rows01088_01152 :=
  screenA537900Block01088_01120.append screenA537900Block01120_01152

def screenA537900Rows01024_01152 : List CellEndpoint := screenA537900Rows01024_01088++screenA537900Rows01088_01152
theorem screenA537900Block01024_01152 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01024 screenA537900Boundary01152 screenA537900Rows01024_01152 :=
  screenA537900Block01024_01088.append screenA537900Block01088_01152

def screenA537900Rows01152_01216 : List CellEndpoint := screenA537900Rows01152_01184++screenA537900Rows01184_01216
theorem screenA537900Block01152_01216 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01152 screenA537900Boundary01216 screenA537900Rows01152_01216 :=
  screenA537900Block01152_01184.append screenA537900Block01184_01216

def screenA537900Rows01216_01280 : List CellEndpoint := screenA537900Rows01216_01248++screenA537900Rows01248_01280
theorem screenA537900Block01216_01280 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01216 screenA537900Boundary01280 screenA537900Rows01216_01280 :=
  screenA537900Block01216_01248.append screenA537900Block01248_01280

def screenA537900Rows01152_01280 : List CellEndpoint := screenA537900Rows01152_01216++screenA537900Rows01216_01280
theorem screenA537900Block01152_01280 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01152 screenA537900Boundary01280 screenA537900Rows01152_01280 :=
  screenA537900Block01152_01216.append screenA537900Block01216_01280

def screenA537900Rows01024_01280 : List CellEndpoint := screenA537900Rows01024_01152++screenA537900Rows01152_01280
theorem screenA537900Block01024_01280 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01024 screenA537900Boundary01280 screenA537900Rows01024_01280 :=
  screenA537900Block01024_01152.append screenA537900Block01152_01280

def screenA537900Rows01280_01344 : List CellEndpoint := screenA537900Rows01280_01312++screenA537900Rows01312_01344
theorem screenA537900Block01280_01344 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01280 screenA537900Boundary01344 screenA537900Rows01280_01344 :=
  screenA537900Block01280_01312.append screenA537900Block01312_01344

def screenA537900Rows01344_01408 : List CellEndpoint := screenA537900Rows01344_01376++screenA537900Rows01376_01408
theorem screenA537900Block01344_01408 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01344 screenA537900Boundary01408 screenA537900Rows01344_01408 :=
  screenA537900Block01344_01376.append screenA537900Block01376_01408

def screenA537900Rows01280_01408 : List CellEndpoint := screenA537900Rows01280_01344++screenA537900Rows01344_01408
theorem screenA537900Block01280_01408 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01280 screenA537900Boundary01408 screenA537900Rows01280_01408 :=
  screenA537900Block01280_01344.append screenA537900Block01344_01408

def screenA537900Rows01408_01472 : List CellEndpoint := screenA537900Rows01408_01440++screenA537900Rows01440_01472
theorem screenA537900Block01408_01472 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01408 screenA537900Boundary01472 screenA537900Rows01408_01472 :=
  screenA537900Block01408_01440.append screenA537900Block01440_01472

def screenA537900Rows01472_01536 : List CellEndpoint := screenA537900Rows01472_01504++screenA537900Rows01504_01536
theorem screenA537900Block01472_01536 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01472 screenA537900Boundary01536 screenA537900Rows01472_01536 :=
  screenA537900Block01472_01504.append screenA537900Block01504_01536

def screenA537900Rows01408_01536 : List CellEndpoint := screenA537900Rows01408_01472++screenA537900Rows01472_01536
theorem screenA537900Block01408_01536 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01408 screenA537900Boundary01536 screenA537900Rows01408_01536 :=
  screenA537900Block01408_01472.append screenA537900Block01472_01536

def screenA537900Rows01280_01536 : List CellEndpoint := screenA537900Rows01280_01408++screenA537900Rows01408_01536
theorem screenA537900Block01280_01536 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01280 screenA537900Boundary01536 screenA537900Rows01280_01536 :=
  screenA537900Block01280_01408.append screenA537900Block01408_01536

def screenA537900Rows01024_01536 : List CellEndpoint := screenA537900Rows01024_01280++screenA537900Rows01280_01536
theorem screenA537900Block01024_01536 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01024 screenA537900Boundary01536 screenA537900Rows01024_01536 :=
  screenA537900Block01024_01280.append screenA537900Block01280_01536

end V8.RealModel.ScreenGrid
