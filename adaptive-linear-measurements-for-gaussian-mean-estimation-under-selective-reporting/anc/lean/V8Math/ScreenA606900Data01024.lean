import V8Math.ScreenA606900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA606900Rows01024_01056 : List CellEndpoint := [
  ⟨4784753,5001271⟩,
  ⟨4784361,5000895⟩,
  ⟨4783969,5000519⟩,
  ⟨4783578,5000143⟩,
  ⟨4783188,4999768⟩,
  ⟨4782797,4999393⟩,
  ⟨4782407,4999018⟩,
  ⟨4782018,4998644⟩,
  ⟨4781628,4998270⟩,
  ⟨4781239,4997896⟩,
  ⟨4780851,4997523⟩,
  ⟨4780463,4997150⟩,
  ⟨4780075,4996777⟩,
  ⟨4779687,4996405⟩,
  ⟨4779300,4996033⟩,
  ⟨4778913,4995662⟩,
  ⟨4778526,4995290⟩,
  ⟨4778140,4994919⟩,
  ⟨4777754,4994549⟩,
  ⟨4777369,4994179⟩,
  ⟨4776984,4993809⟩,
  ⟨4776599,4993439⟩,
  ⟨4776214,4993070⟩,
  ⟨4775830,4992701⟩,
  ⟨4775446,4992332⟩,
  ⟨4775063,4991964⟩,
  ⟨4774680,4991596⟩,
  ⟨4774297,4991228⟩,
  ⟨4773914,4990861⟩,
  ⟨4773532,4990494⟩,
  ⟨4773151,4990127⟩,
  ⟨4772769,4989761⟩
]

theorem screenA606900Block01024_01056 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01024 screenA606900Boundary01056 screenA606900Rows01024_01056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 1024 screenA606900Rows01024_01056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows01056_01088 : List CellEndpoint := [
  ⟨4772388,4989395⟩,
  ⟨4772007,4989029⟩,
  ⟨4771627,4988663⟩,
  ⟨4771246,4988298⟩,
  ⟨4770867,4987934⟩,
  ⟨4770487,4987569⟩,
  ⟨4770108,4987205⟩,
  ⟨4769729,4986841⟩,
  ⟨4769351,4986478⟩,
  ⟨4768973,4986115⟩,
  ⟨4768595,4985752⟩,
  ⟨4768217,4985389⟩,
  ⟨4767840,4985027⟩,
  ⟨4767463,4984665⟩,
  ⟨4767087,4984303⟩,
  ⟨4766710,4983942⟩,
  ⟨4766334,4983581⟩,
  ⟨4765959,4983220⟩,
  ⟨4765584,4982860⟩,
  ⟨4765209,4982500⟩,
  ⟨4764834,4982140⟩,
  ⟨4764460,4981781⟩,
  ⟨4764086,4981422⟩,
  ⟨4763712,4981063⟩,
  ⟨4763339,4980704⟩,
  ⟨4762966,4980346⟩,
  ⟨4762593,4979988⟩,
  ⟨4762221,4979631⟩,
  ⟨4761849,4979274⟩,
  ⟨4761477,4978917⟩,
  ⟨4761106,4978560⟩,
  ⟨4760734,4978204⟩
]

theorem screenA606900Block01056_01088 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01056 screenA606900Boundary01088 screenA606900Rows01056_01088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 1056 screenA606900Rows01056_01088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows01088_01120 : List CellEndpoint := [
  ⟨4760364,4977848⟩,
  ⟨4759993,4977492⟩,
  ⟨4759623,4977136⟩,
  ⟨4759253,4976781⟩,
  ⟨4758884,4976426⟩,
  ⟨4758514,4976072⟩,
  ⟨4758145,4975718⟩,
  ⟨4757777,4975364⟩,
  ⟨4757408,4975010⟩,
  ⟨4757040,4974657⟩,
  ⟨4756673,4974304⟩,
  ⟨4756305,4973951⟩,
  ⟨4755938,4973598⟩,
  ⟨4755572,4973246⟩,
  ⟨4755205,4972894⟩,
  ⟨4754839,4972543⟩,
  ⟨4754473,4972192⟩,
  ⟨4754108,4971841⟩,
  ⟨4753742,4971490⟩,
  ⟨4753377,4971140⟩,
  ⟨4753013,4970790⟩,
  ⟨4752648,4970440⟩,
  ⟨4752284,4970090⟩,
  ⟨4751921,4969741⟩,
  ⟨4751557,4969392⟩,
  ⟨4751194,4969044⟩,
  ⟨4750831,4968695⟩,
  ⟨4750469,4968347⟩,
  ⟨4750107,4967999⟩,
  ⟨4749745,4967652⟩,
  ⟨4749383,4967305⟩,
  ⟨4749022,4966958⟩
]

theorem screenA606900Block01088_01120 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01088 screenA606900Boundary01120 screenA606900Rows01088_01120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 1088 screenA606900Rows01088_01120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows01120_01152 : List CellEndpoint := [
  ⟨4748661,4966611⟩,
  ⟨4748300,4966265⟩,
  ⟨4747939,4965919⟩,
  ⟨4747579,4965573⟩,
  ⟨4747219,4965228⟩,
  ⟨4746860,4964883⟩,
  ⟨4746501,4964538⟩,
  ⟨4746142,4964193⟩,
  ⟨4745783,4963849⟩,
  ⟨4745425,4963505⟩,
  ⟨4745067,4963161⟩,
  ⟨4744709,4962817⟩,
  ⟨4744351,4962474⟩,
  ⟨4743994,4962131⟩,
  ⟨4743637,4961789⟩,
  ⟨4743280,4961446⟩,
  ⟨4742924,4961104⟩,
  ⟨4742568,4960763⟩,
  ⟨4742212,4960421⟩,
  ⟨4741857,4960080⟩,
  ⟨4741502,4959739⟩,
  ⟨4741147,4959398⟩,
  ⟨4740792,4959058⟩,
  ⟨4740438,4958718⟩,
  ⟨4740084,4958378⟩,
  ⟨4739730,4958038⟩,
  ⟨4739376,4957699⟩,
  ⟨4739023,4957360⟩,
  ⟨4738670,4957021⟩,
  ⟨4738318,4956683⟩,
  ⟨4737965,4956344⟩,
  ⟨4737613,4956006⟩
]

theorem screenA606900Block01120_01152 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01120 screenA606900Boundary01152 screenA606900Rows01120_01152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 1120 screenA606900Rows01120_01152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows01152_01184 : List CellEndpoint := [
  ⟨4737261,4955669⟩,
  ⟨4736910,4955331⟩,
  ⟨4736559,4954994⟩,
  ⟨4736208,4954657⟩,
  ⟨4735857,4954321⟩,
  ⟨4735507,4953985⟩,
  ⟨4735157,4953649⟩,
  ⟨4734807,4953313⟩,
  ⟨4734457,4952977⟩,
  ⟨4734108,4952642⟩,
  ⟨4733759,4952307⟩,
  ⟨4733410,4951972⟩,
  ⟨4733062,4951638⟩,
  ⟨4732714,4951304⟩,
  ⟨4732366,4950970⟩,
  ⟨4732018,4950636⟩,
  ⟨4731671,4950303⟩,
  ⟨4731324,4949970⟩,
  ⟨4730977,4949637⟩,
  ⟨4730630,4949304⟩,
  ⟨4730284,4948972⟩,
  ⟨4729938,4948640⟩,
  ⟨4729592,4948308⟩,
  ⟨4729247,4947977⟩,
  ⟨4728902,4947645⟩,
  ⟨4728557,4947314⟩,
  ⟨4728212,4946984⟩,
  ⟨4727868,4946653⟩,
  ⟨4727524,4946323⟩,
  ⟨4727180,4945993⟩,
  ⟨4726836,4945663⟩,
  ⟨4726493,4945334⟩
]

theorem screenA606900Block01152_01184 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01152 screenA606900Boundary01184 screenA606900Rows01152_01184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 1152 screenA606900Rows01152_01184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows01184_01216 : List CellEndpoint := [
  ⟨4726150,4945005⟩,
  ⟨4725807,4944676⟩,
  ⟨4725465,4944347⟩,
  ⟨4725122,4944019⟩,
  ⟨4724780,4943690⟩,
  ⟨4724439,4943362⟩,
  ⟨4724097,4943035⟩,
  ⟨4723756,4942707⟩,
  ⟨4723415,4942380⟩,
  ⟨4723074,4942053⟩,
  ⟨4722734,4941727⟩,
  ⟨4722394,4941400⟩,
  ⟨4722054,4941074⟩,
  ⟨4721715,4940748⟩,
  ⟨4721375,4940423⟩,
  ⟨4721036,4940097⟩,
  ⟨4720697,4939772⟩,
  ⟨4720359,4939447⟩,
  ⟨4720020,4939123⟩,
  ⟨4719682,4938798⟩,
  ⟨4719345,4938474⟩,
  ⟨4719007,4938150⟩,
  ⟨4718670,4937827⟩,
  ⟨4718333,4937503⟩,
  ⟨4717996,4937180⟩,
  ⟨4717659,4936857⟩,
  ⟨4717323,4936535⟩,
  ⟨4716987,4936212⟩,
  ⟨4716652,4935890⟩,
  ⟨4716316,4935568⟩,
  ⟨4715981,4935247⟩,
  ⟨4715646,4934925⟩
]

theorem screenA606900Block01184_01216 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01184 screenA606900Boundary01216 screenA606900Rows01184_01216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 1184 screenA606900Rows01184_01216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows01216_01248 : List CellEndpoint := [
  ⟨4715311,4934604⟩,
  ⟨4714977,4934283⟩,
  ⟨4714642,4933963⟩,
  ⟨4714308,4933642⟩,
  ⟨4713975,4933322⟩,
  ⟨4713641,4933002⟩,
  ⟨4713308,4932682⟩,
  ⟨4712975,4932363⟩,
  ⟨4712642,4932044⟩,
  ⟨4712310,4931725⟩,
  ⟨4711978,4931406⟩,
  ⟨4711646,4931087⟩,
  ⟨4711314,4930769⟩,
  ⟨4710983,4930451⟩,
  ⟨4710651,4930133⟩,
  ⟨4710320,4929816⟩,
  ⟨4709990,4929499⟩,
  ⟨4709659,4929182⟩,
  ⟨4709329,4928865⟩,
  ⟨4708999,4928548⟩,
  ⟨4708669,4928232⟩,
  ⟨4708340,4927916⟩,
  ⟨4708011,4927600⟩,
  ⟨4707682,4927284⟩,
  ⟨4707353,4926969⟩,
  ⟨4707024,4926654⟩,
  ⟨4706696,4926339⟩,
  ⟨4706368,4926024⟩,
  ⟨4706040,4925710⟩,
  ⟨4705713,4925395⟩,
  ⟨4705385,4925081⟩,
  ⟨4705058,4924768⟩
]

theorem screenA606900Block01216_01248 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01216 screenA606900Boundary01248 screenA606900Rows01216_01248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 1216 screenA606900Rows01216_01248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows01248_01280 : List CellEndpoint := [
  ⟨4704731,4924454⟩,
  ⟨4704405,4924141⟩,
  ⟨4704079,4923828⟩,
  ⟨4703752,4923515⟩,
  ⟨4703427,4923202⟩,
  ⟨4703101,4922890⟩,
  ⟨4702776,4922578⟩,
  ⟨4702450,4922266⟩,
  ⟨4702126,4921954⟩,
  ⟨4701801,4921643⟩,
  ⟨4701476,4921332⟩,
  ⟨4701152,4921021⟩,
  ⟨4700828,4920710⟩,
  ⟨4700505,4920400⟩,
  ⟨4700181,4920089⟩,
  ⟨4699858,4919779⟩,
  ⟨4699535,4919469⟩,
  ⟨4699212,4919160⟩,
  ⟨4698889,4918850⟩,
  ⟨4698567,4918541⟩,
  ⟨4698245,4918232⟩,
  ⟨4697923,4917924⟩,
  ⟨4697602,4917615⟩,
  ⟨4697280,4917307⟩,
  ⟨4696959,4916999⟩,
  ⟨4696638,4916691⟩,
  ⟨4696318,4916383⟩,
  ⟨4695997,4916076⟩,
  ⟨4695677,4915769⟩,
  ⟨4695357,4915462⟩,
  ⟨4695037,4915155⟩,
  ⟨4694718,4914849⟩
]

theorem screenA606900Block01248_01280 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01248 screenA606900Boundary01280 screenA606900Rows01248_01280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 1248 screenA606900Rows01248_01280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows01280_01312 : List CellEndpoint := [
  ⟨4694398,4914543⟩,
  ⟨4694079,4914236⟩,
  ⟨4693760,4913931⟩,
  ⟨4693442,4913625⟩,
  ⟨4693123,4913320⟩,
  ⟨4692805,4913015⟩,
  ⟨4692487,4912710⟩,
  ⟨4692170,4912405⟩,
  ⟨4691852,4912100⟩,
  ⟨4691535,4911796⟩,
  ⟨4691218,4911492⟩,
  ⟨4690901,4911188⟩,
  ⟨4690584,4910885⟩,
  ⟨4690268,4910581⟩,
  ⟨4689952,4910278⟩,
  ⟨4689636,4909975⟩,
  ⟨4689320,4909672⟩,
  ⟨4689005,4909370⟩,
  ⟨4688690,4909068⟩,
  ⟨4688375,4908765⟩,
  ⟨4688060,4908464⟩,
  ⟨4687745,4908162⟩,
  ⟨4687431,4907860⟩,
  ⟨4687117,4907559⟩,
  ⟨4686803,4907258⟩,
  ⟨4686489,4906957⟩,
  ⟨4686176,4906657⟩,
  ⟨4685863,4906356⟩,
  ⟨4685550,4906056⟩,
  ⟨4685237,4905756⟩,
  ⟨4684924,4905456⟩,
  ⟨4684612,4905157⟩
]

theorem screenA606900Block01280_01312 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01280 screenA606900Boundary01312 screenA606900Rows01280_01312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 1280 screenA606900Rows01280_01312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows01312_01344 : List CellEndpoint := [
  ⟨4684300,4904858⟩,
  ⟨4683988,4904559⟩,
  ⟨4683676,4904260⟩,
  ⟨4683365,4903961⟩,
  ⟨4683053,4903662⟩,
  ⟨4682742,4903364⟩,
  ⟨4682431,4903066⟩,
  ⟨4682121,4902768⟩,
  ⟨4681810,4902471⟩,
  ⟨4681500,4902173⟩,
  ⟨4681190,4901876⟩,
  ⟨4680881,4901579⟩,
  ⟨4680571,4901282⟩,
  ⟨4680262,4900985⟩,
  ⟨4679953,4900689⟩,
  ⟨4679644,4900393⟩,
  ⟨4679335,4900097⟩,
  ⟨4679027,4899801⟩,
  ⟨4678718,4899506⟩,
  ⟨4678410,4899210⟩,
  ⟨4678102,4898915⟩,
  ⟨4677795,4898620⟩,
  ⟨4677487,4898325⟩,
  ⟨4677180,4898031⟩,
  ⟨4676873,4897736⟩,
  ⟨4676566,4897442⟩,
  ⟨4676260,4897148⟩,
  ⟨4675954,4896855⟩,
  ⟨4675647,4896561⟩,
  ⟨4675341,4896268⟩,
  ⟨4675036,4895975⟩,
  ⟨4674730,4895682⟩
]

theorem screenA606900Block01312_01344 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01312 screenA606900Boundary01344 screenA606900Rows01312_01344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 1312 screenA606900Rows01312_01344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows01344_01376 : List CellEndpoint := [
  ⟨4674425,4895389⟩,
  ⟨4674120,4895096⟩,
  ⟨4673815,4894804⟩,
  ⟨4673510,4894512⟩,
  ⟨4673206,4894220⟩,
  ⟨4672902,4893928⟩,
  ⟨4672597,4893637⟩,
  ⟨4672294,4893345⟩,
  ⟨4671990,4893054⟩,
  ⟨4671687,4892763⟩,
  ⟨4671383,4892473⟩,
  ⟨4671080,4892182⟩,
  ⟨4670777,4891892⟩,
  ⟨4670475,4891602⟩,
  ⟨4670172,4891312⟩,
  ⟨4669870,4891022⟩,
  ⟨4669568,4890733⟩,
  ⟨4669266,4890443⟩,
  ⟨4668965,4890154⟩,
  ⟨4668663,4889865⟩,
  ⟨4668362,4889576⟩,
  ⟨4668061,4889288⟩,
  ⟨4667760,4888999⟩,
  ⟨4667460,4888711⟩,
  ⟨4667159,4888423⟩,
  ⟨4666859,4888136⟩,
  ⟨4666559,4887848⟩,
  ⟨4666260,4887561⟩,
  ⟨4665960,4887273⟩,
  ⟨4665661,4886986⟩,
  ⟨4665361,4886700⟩,
  ⟨4665062,4886413⟩
]

theorem screenA606900Block01344_01376 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01344 screenA606900Boundary01376 screenA606900Rows01344_01376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 1344 screenA606900Rows01344_01376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows01376_01408 : List CellEndpoint := [
  ⟨4664764,4886127⟩,
  ⟨4664465,4885840⟩,
  ⟨4664167,4885554⟩,
  ⟨4663869,4885268⟩,
  ⟨4663571,4884983⟩,
  ⟨4663273,4884697⟩,
  ⟨4662975,4884412⟩,
  ⟨4662678,4884127⟩,
  ⟨4662381,4883842⟩,
  ⟨4662084,4883557⟩,
  ⟨4661787,4883273⟩,
  ⟨4661490,4882989⟩,
  ⟨4661194,4882705⟩,
  ⟨4660898,4882421⟩,
  ⟨4660602,4882137⟩,
  ⟨4660306,4881853⟩,
  ⟨4660010,4881570⟩,
  ⟨4659715,4881287⟩,
  ⟨4659419,4881004⟩,
  ⟨4659124,4880721⟩,
  ⟨4658830,4880438⟩,
  ⟨4658535,4880156⟩,
  ⟨4658240,4879874⟩,
  ⟨4657946,4879592⟩,
  ⟨4657652,4879310⟩,
  ⟨4657358,4879028⟩,
  ⟨4657065,4878747⟩,
  ⟨4656771,4878465⟩,
  ⟨4656478,4878184⟩,
  ⟨4656185,4877903⟩,
  ⟨4655892,4877622⟩,
  ⟨4655599,4877342⟩
]

theorem screenA606900Block01376_01408 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01376 screenA606900Boundary01408 screenA606900Rows01376_01408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 1376 screenA606900Rows01376_01408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows01408_01440 : List CellEndpoint := [
  ⟨4655306,4877061⟩,
  ⟨4655014,4876781⟩,
  ⟨4654722,4876501⟩,
  ⟨4654430,4876221⟩,
  ⟨4654138,4875942⟩,
  ⟨4653847,4875662⟩,
  ⟨4653555,4875383⟩,
  ⟨4653264,4875104⟩,
  ⟨4652973,4874825⟩,
  ⟨4652682,4874546⟩,
  ⟨4652392,4874268⟩,
  ⟨4652101,4873989⟩,
  ⟨4651811,4873711⟩,
  ⟨4651521,4873433⟩,
  ⟨4651231,4873155⟩,
  ⟨4650941,4872878⟩,
  ⟨4650652,4872600⟩,
  ⟨4650362,4872323⟩,
  ⟨4650073,4872046⟩,
  ⟨4649784,4871769⟩,
  ⟨4649495,4871492⟩,
  ⟨4649207,4871215⟩,
  ⟨4648918,4870939⟩,
  ⟨4648630,4870663⟩,
  ⟨4648342,4870387⟩,
  ⟨4648054,4870111⟩,
  ⟨4647767,4869835⟩,
  ⟨4647479,4869560⟩,
  ⟨4647192,4869284⟩,
  ⟨4646905,4869009⟩,
  ⟨4646618,4868734⟩,
  ⟨4646331,4868459⟩
]

theorem screenA606900Block01408_01440 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01408 screenA606900Boundary01440 screenA606900Rows01408_01440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 1408 screenA606900Rows01408_01440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows01440_01472 : List CellEndpoint := [
  ⟨4646044,4868185⟩,
  ⟨4645758,4867910⟩,
  ⟨4645472,4867636⟩,
  ⟨4645186,4867362⟩,
  ⟨4644900,4867088⟩,
  ⟨4644614,4866814⟩,
  ⟨4644329,4866541⟩,
  ⟨4644044,4866267⟩,
  ⟨4643758,4865994⟩,
  ⟨4643474,4865721⟩,
  ⟨4643189,4865448⟩,
  ⟨4642904,4865176⟩,
  ⟨4642620,4864903⟩,
  ⟨4642336,4864631⟩,
  ⟨4642052,4864358⟩,
  ⟨4641768,4864086⟩,
  ⟨4641484,4863815⟩,
  ⟨4641201,4863543⟩,
  ⟨4640917,4863272⟩,
  ⟨4640634,4863000⟩,
  ⟨4640351,4862729⟩,
  ⟨4640068,4862458⟩,
  ⟨4639786,4862187⟩,
  ⟨4639503,4861917⟩,
  ⟨4639221,4861646⟩,
  ⟨4638939,4861376⟩,
  ⟨4638657,4861106⟩,
  ⟨4638375,4860836⟩,
  ⟨4638094,4860566⟩,
  ⟨4637812,4860296⟩,
  ⟨4637531,4860027⟩,
  ⟨4637250,4859758⟩
]

theorem screenA606900Block01440_01472 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01440 screenA606900Boundary01472 screenA606900Rows01440_01472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 1440 screenA606900Rows01440_01472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows01472_01504 : List CellEndpoint := [
  ⟨4636969,4859489⟩,
  ⟨4636689,4859220⟩,
  ⟨4636408,4858951⟩,
  ⟨4636128,4858682⟩,
  ⟨4635848,4858414⟩,
  ⟨4635568,4858146⟩,
  ⟨4635288,4857878⟩,
  ⟨4635008,4857610⟩,
  ⟨4634729,4857342⟩,
  ⟨4634450,4857074⟩,
  ⟨4634171,4856807⟩,
  ⟨4633892,4856540⟩,
  ⟨4633613,4856273⟩,
  ⟨4633334,4856006⟩,
  ⟨4633056,4855739⟩,
  ⟨4632778,4855472⟩,
  ⟨4632500,4855206⟩,
  ⟨4632222,4854940⟩,
  ⟨4631944,4854674⟩,
  ⟨4631666,4854408⟩,
  ⟨4631389,4854142⟩,
  ⟨4631112,4853876⟩,
  ⟨4630835,4853611⟩,
  ⟨4630558,4853346⟩,
  ⟨4630281,4853081⟩,
  ⟨4630005,4852816⟩,
  ⟨4629728,4852551⟩,
  ⟨4629452,4852286⟩,
  ⟨4629176,4852022⟩,
  ⟨4628900,4851758⟩,
  ⟨4628624,4851493⟩,
  ⟨4628349,4851229⟩
]

theorem screenA606900Block01472_01504 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01472 screenA606900Boundary01504 screenA606900Rows01472_01504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 1472 screenA606900Rows01472_01504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows01504_01536 : List CellEndpoint := [
  ⟨4628073,4850966⟩,
  ⟨4627798,4850702⟩,
  ⟨4627523,4850439⟩,
  ⟨4627248,4850175⟩,
  ⟨4626974,4849912⟩,
  ⟨4626699,4849649⟩,
  ⟨4626425,4849386⟩,
  ⟨4626151,4849124⟩,
  ⟨4625877,4848861⟩,
  ⟨4625603,4848599⟩,
  ⟨4625329,4848337⟩,
  ⟨4625056,4848074⟩,
  ⟨4624782,4847813⟩,
  ⟨4624509,4847551⟩,
  ⟨4624236,4847289⟩,
  ⟨4623963,4847028⟩,
  ⟨4623690,4846767⟩,
  ⟨4623418,4846506⟩,
  ⟨4623145,4846245⟩,
  ⟨4622873,4845984⟩,
  ⟨4622601,4845723⟩,
  ⟨4622329,4845463⟩,
  ⟨4622058,4845203⟩,
  ⟨4621786,4844943⟩,
  ⟨4621515,4844683⟩,
  ⟨4621243,4844423⟩,
  ⟨4620972,4844163⟩,
  ⟨4620701,4843904⟩,
  ⟨4620431,4843644⟩,
  ⟨4620160,4843385⟩,
  ⟨4619890,4843126⟩,
  ⟨4619619,4842867⟩
]

theorem screenA606900Block01504_01536 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01504 screenA606900Boundary01536 screenA606900Rows01504_01536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 1504 screenA606900Rows01504_01536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows01024_01088 : List CellEndpoint := screenA606900Rows01024_01056++screenA606900Rows01056_01088
theorem screenA606900Block01024_01088 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01024 screenA606900Boundary01088 screenA606900Rows01024_01088 :=
  screenA606900Block01024_01056.append screenA606900Block01056_01088

def screenA606900Rows01088_01152 : List CellEndpoint := screenA606900Rows01088_01120++screenA606900Rows01120_01152
theorem screenA606900Block01088_01152 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01088 screenA606900Boundary01152 screenA606900Rows01088_01152 :=
  screenA606900Block01088_01120.append screenA606900Block01120_01152

def screenA606900Rows01024_01152 : List CellEndpoint := screenA606900Rows01024_01088++screenA606900Rows01088_01152
theorem screenA606900Block01024_01152 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01024 screenA606900Boundary01152 screenA606900Rows01024_01152 :=
  screenA606900Block01024_01088.append screenA606900Block01088_01152

def screenA606900Rows01152_01216 : List CellEndpoint := screenA606900Rows01152_01184++screenA606900Rows01184_01216
theorem screenA606900Block01152_01216 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01152 screenA606900Boundary01216 screenA606900Rows01152_01216 :=
  screenA606900Block01152_01184.append screenA606900Block01184_01216

def screenA606900Rows01216_01280 : List CellEndpoint := screenA606900Rows01216_01248++screenA606900Rows01248_01280
theorem screenA606900Block01216_01280 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01216 screenA606900Boundary01280 screenA606900Rows01216_01280 :=
  screenA606900Block01216_01248.append screenA606900Block01248_01280

def screenA606900Rows01152_01280 : List CellEndpoint := screenA606900Rows01152_01216++screenA606900Rows01216_01280
theorem screenA606900Block01152_01280 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01152 screenA606900Boundary01280 screenA606900Rows01152_01280 :=
  screenA606900Block01152_01216.append screenA606900Block01216_01280

def screenA606900Rows01024_01280 : List CellEndpoint := screenA606900Rows01024_01152++screenA606900Rows01152_01280
theorem screenA606900Block01024_01280 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01024 screenA606900Boundary01280 screenA606900Rows01024_01280 :=
  screenA606900Block01024_01152.append screenA606900Block01152_01280

def screenA606900Rows01280_01344 : List CellEndpoint := screenA606900Rows01280_01312++screenA606900Rows01312_01344
theorem screenA606900Block01280_01344 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01280 screenA606900Boundary01344 screenA606900Rows01280_01344 :=
  screenA606900Block01280_01312.append screenA606900Block01312_01344

def screenA606900Rows01344_01408 : List CellEndpoint := screenA606900Rows01344_01376++screenA606900Rows01376_01408
theorem screenA606900Block01344_01408 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01344 screenA606900Boundary01408 screenA606900Rows01344_01408 :=
  screenA606900Block01344_01376.append screenA606900Block01376_01408

def screenA606900Rows01280_01408 : List CellEndpoint := screenA606900Rows01280_01344++screenA606900Rows01344_01408
theorem screenA606900Block01280_01408 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01280 screenA606900Boundary01408 screenA606900Rows01280_01408 :=
  screenA606900Block01280_01344.append screenA606900Block01344_01408

def screenA606900Rows01408_01472 : List CellEndpoint := screenA606900Rows01408_01440++screenA606900Rows01440_01472
theorem screenA606900Block01408_01472 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01408 screenA606900Boundary01472 screenA606900Rows01408_01472 :=
  screenA606900Block01408_01440.append screenA606900Block01440_01472

def screenA606900Rows01472_01536 : List CellEndpoint := screenA606900Rows01472_01504++screenA606900Rows01504_01536
theorem screenA606900Block01472_01536 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01472 screenA606900Boundary01536 screenA606900Rows01472_01536 :=
  screenA606900Block01472_01504.append screenA606900Block01504_01536

def screenA606900Rows01408_01536 : List CellEndpoint := screenA606900Rows01408_01472++screenA606900Rows01472_01536
theorem screenA606900Block01408_01536 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01408 screenA606900Boundary01536 screenA606900Rows01408_01536 :=
  screenA606900Block01408_01472.append screenA606900Block01472_01536

def screenA606900Rows01280_01536 : List CellEndpoint := screenA606900Rows01280_01408++screenA606900Rows01408_01536
theorem screenA606900Block01280_01536 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01280 screenA606900Boundary01536 screenA606900Rows01280_01536 :=
  screenA606900Block01280_01408.append screenA606900Block01408_01536

def screenA606900Rows01024_01536 : List CellEndpoint := screenA606900Rows01024_01280++screenA606900Rows01280_01536
theorem screenA606900Block01024_01536 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01024 screenA606900Boundary01536 screenA606900Rows01024_01536 :=
  screenA606900Block01024_01280.append screenA606900Block01280_01536

end V8.RealModel.ScreenGrid
