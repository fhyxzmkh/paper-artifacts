import V8Math.ScreenB592400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB592400Rows01024_01056 : List CellEndpoint := [
  ⟨4779841,4996558⟩,
  ⟨4779449,4996181⟩,
  ⟨4779057,4995805⟩,
  ⟨4778666,4995429⟩,
  ⟨4778275,4995053⟩,
  ⟨4777884,4994678⟩,
  ⟨4777493,4994303⟩,
  ⟨4777103,4993928⟩,
  ⟨4776714,4993554⟩,
  ⟨4776324,4993180⟩,
  ⟨4775935,4992806⟩,
  ⟨4775547,4992433⟩,
  ⟨4775159,4992060⟩,
  ⟨4774771,4991688⟩,
  ⟨4774383,4991315⟩,
  ⟨4773996,4990943⟩,
  ⟨4773609,4990572⟩,
  ⟨4773222,4990200⟩,
  ⟨4772836,4989829⟩,
  ⟨4772450,4989459⟩,
  ⟨4772065,4989089⟩,
  ⟨4771679,4988719⟩,
  ⟨4771295,4988349⟩,
  ⟨4770910,4987980⟩,
  ⟨4770526,4987611⟩,
  ⟨4770142,4987242⟩,
  ⟨4769759,4986874⟩,
  ⟨4769375,4986506⟩,
  ⟨4768992,4986138⟩,
  ⟨4768610,4985771⟩,
  ⟨4768228,4985404⟩,
  ⟨4767846,4985037⟩
]

theorem screenB592400Block01024_01056 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01024 screenB592400Boundary01056 screenB592400Rows01024_01056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 1024 screenB592400Rows01024_01056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows01056_01088 : List CellEndpoint := [
  ⟨4767464,4984671⟩,
  ⟨4767083,4984305⟩,
  ⟨4766702,4983939⟩,
  ⟨4766322,4983574⟩,
  ⟨4765942,4983208⟩,
  ⟨4765562,4982844⟩,
  ⟨4765182,4982479⟩,
  ⟨4764803,4982115⟩,
  ⟨4764424,4981751⟩,
  ⟨4764046,4981388⟩,
  ⟨4763668,4981025⟩,
  ⟨4763290,4980662⟩,
  ⟨4762912,4980299⟩,
  ⟨4762535,4979937⟩,
  ⟨4762158,4979575⟩,
  ⟨4761781,4979213⟩,
  ⟨4761405,4978852⟩,
  ⟨4761029,4978491⟩,
  ⟨4760654,4978130⟩,
  ⟨4760278,4977770⟩,
  ⟨4759903,4977410⟩,
  ⟨4759529,4977050⟩,
  ⟨4759154,4976691⟩,
  ⟨4758780,4976332⟩,
  ⟨4758407,4975973⟩,
  ⟨4758033,4975614⟩,
  ⟨4757660,4975256⟩,
  ⟨4757288,4974898⟩,
  ⟨4756915,4974541⟩,
  ⟨4756543,4974183⟩,
  ⟨4756171,4973826⟩,
  ⟨4755800,4973470⟩
]

theorem screenB592400Block01056_01088 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01056 screenB592400Boundary01088 screenB592400Rows01056_01088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 1056 screenB592400Rows01056_01088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows01088_01120 : List CellEndpoint := [
  ⟨4755429,4973113⟩,
  ⟨4755058,4972757⟩,
  ⟨4754687,4972402⟩,
  ⟨4754317,4972046⟩,
  ⟨4753947,4971691⟩,
  ⟨4753578,4971336⟩,
  ⟨4753208,4970982⟩,
  ⟨4752839,4970627⟩,
  ⟨4752471,4970273⟩,
  ⟨4752102,4969920⟩,
  ⟨4751734,4969566⟩,
  ⟨4751367,4969213⟩,
  ⟨4750999,4968861⟩,
  ⟨4750632,4968508⟩,
  ⟨4750265,4968156⟩,
  ⟨4749899,4967804⟩,
  ⟨4749532,4967453⟩,
  ⟨4749167,4967101⟩,
  ⟨4748801,4966750⟩,
  ⟨4748436,4966400⟩,
  ⟨4748071,4966049⟩,
  ⟨4747706,4965699⟩,
  ⟨4747342,4965349⟩,
  ⟨4746978,4965000⟩,
  ⟨4746614,4964651⟩,
  ⟨4746250,4964302⟩,
  ⟨4745887,4963953⟩,
  ⟨4745524,4963605⟩,
  ⟨4745162,4963257⟩,
  ⟨4744799,4962909⟩,
  ⟨4744437,4962561⟩,
  ⟨4744076,4962214⟩
]

theorem screenB592400Block01088_01120 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01088 screenB592400Boundary01120 screenB592400Rows01088_01120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 1088 screenB592400Rows01088_01120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows01120_01152 : List CellEndpoint := [
  ⟨4743714,4961867⟩,
  ⟨4743353,4961521⟩,
  ⟨4742993,4961174⟩,
  ⟨4742632,4960828⟩,
  ⟨4742272,4960482⟩,
  ⟨4741912,4960137⟩,
  ⟨4741552,4959792⟩,
  ⟨4741193,4959447⟩,
  ⟨4740834,4959102⟩,
  ⟨4740475,4958758⟩,
  ⟨4740117,4958414⟩,
  ⟨4739759,4958070⟩,
  ⟨4739401,4957727⟩,
  ⟨4739043,4957383⟩,
  ⟨4738686,4957040⟩,
  ⟨4738329,4956698⟩,
  ⟨4737972,4956355⟩,
  ⟨4737616,4956013⟩,
  ⟨4737260,4955671⟩,
  ⟨4736904,4955330⟩,
  ⟨4736548,4954989⟩,
  ⟨4736193,4954648⟩,
  ⟨4735838,4954307⟩,
  ⟨4735484,4953966⟩,
  ⟨4735129,4953626⟩,
  ⟨4734775,4953286⟩,
  ⟨4734421,4952947⟩,
  ⟨4734068,4952608⟩,
  ⟨4733714,4952268⟩,
  ⟨4733361,4951930⟩,
  ⟨4733009,4951591⟩,
  ⟨4732656,4951253⟩
]

theorem screenB592400Block01120_01152 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01120 screenB592400Boundary01152 screenB592400Rows01120_01152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 1120 screenB592400Rows01120_01152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows01152_01184 : List CellEndpoint := [
  ⟨4732304,4950915⟩,
  ⟨4731952,4950577⟩,
  ⟨4731601,4950240⟩,
  ⟨4731249,4949903⟩,
  ⟨4730898,4949566⟩,
  ⟨4730548,4949229⟩,
  ⟨4730197,4948893⟩,
  ⟨4729847,4948557⟩,
  ⟨4729497,4948221⟩,
  ⟨4729148,4947885⟩,
  ⟨4728798,4947550⟩,
  ⟨4728449,4947215⟩,
  ⟨4728100,4946880⟩,
  ⟨4727752,4946546⟩,
  ⟨4727404,4946212⟩,
  ⟨4727056,4945878⟩,
  ⟨4726708,4945544⟩,
  ⟨4726361,4945211⟩,
  ⟨4726013,4944878⟩,
  ⟨4725666,4944545⟩,
  ⟨4725320,4944212⟩,
  ⟨4724974,4943880⟩,
  ⟨4724628,4943548⟩,
  ⟨4724282,4943216⟩,
  ⟨4723936,4942884⟩,
  ⟨4723591,4942553⟩,
  ⟨4723246,4942222⟩,
  ⟨4722901,4941891⟩,
  ⟨4722557,4941561⟩,
  ⟨4722213,4941230⟩,
  ⟨4721869,4940900⟩,
  ⟨4721525,4940571⟩
]

theorem screenB592400Block01152_01184 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01152 screenB592400Boundary01184 screenB592400Rows01152_01184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 1152 screenB592400Rows01152_01184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows01184_01216 : List CellEndpoint := [
  ⟨4721182,4940241⟩,
  ⟨4720839,4939912⟩,
  ⟨4720496,4939583⟩,
  ⟨4720153,4939254⟩,
  ⟨4719811,4938926⟩,
  ⟨4719469,4938598⟩,
  ⟨4719127,4938270⟩,
  ⟨4718786,4937942⟩,
  ⟨4718444,4937615⟩,
  ⟨4718103,4937287⟩,
  ⟨4717763,4936960⟩,
  ⟨4717422,4936634⟩,
  ⟨4717082,4936307⟩,
  ⟨4716742,4935981⟩,
  ⟨4716402,4935655⟩,
  ⟨4716063,4935330⟩,
  ⟨4715724,4935004⟩,
  ⟨4715385,4934679⟩,
  ⟨4715046,4934354⟩,
  ⟨4714708,4934029⟩,
  ⟨4714370,4933705⟩,
  ⟨4714032,4933381⟩,
  ⟨4713694,4933057⟩,
  ⟨4713357,4932733⟩,
  ⟨4713020,4932410⟩,
  ⟨4712683,4932087⟩,
  ⟨4712347,4931764⟩,
  ⟨4712010,4931441⟩,
  ⟨4711674,4931119⟩,
  ⟨4711338,4930796⟩,
  ⟨4711003,4930475⟩,
  ⟨4710667,4930153⟩
]

theorem screenB592400Block01184_01216 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01184 screenB592400Boundary01216 screenB592400Rows01184_01216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 1184 screenB592400Rows01184_01216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows01216_01248 : List CellEndpoint := [
  ⟨4710332,4929831⟩,
  ⟨4709998,4929510⟩,
  ⟨4709663,4929189⟩,
  ⟨4709329,4928869⟩,
  ⟨4708995,4928548⟩,
  ⟨4708661,4928228⟩,
  ⟨4708327,4927908⟩,
  ⟨4707994,4927588⟩,
  ⟨4707661,4927269⟩,
  ⟨4707328,4926949⟩,
  ⟨4706996,4926630⟩,
  ⟨4706664,4926312⟩,
  ⟨4706332,4925993⟩,
  ⟨4706000,4925675⟩,
  ⟨4705668,4925357⟩,
  ⟨4705337,4925039⟩,
  ⟨4705006,4924721⟩,
  ⟨4704675,4924404⟩,
  ⟨4704344,4924087⟩,
  ⟨4704014,4923770⟩,
  ⟨4703684,4923453⟩,
  ⟨4703354,4923137⟩,
  ⟨4703025,4922821⟩,
  ⟨4702695,4922505⟩,
  ⟨4702366,4922189⟩,
  ⟨4702038,4921874⟩,
  ⟨4701709,4921559⟩,
  ⟨4701381,4921244⟩,
  ⟨4701052,4920929⟩,
  ⟨4700725,4920614⟩,
  ⟨4700397,4920300⟩,
  ⟨4700070,4919986⟩
]

theorem screenB592400Block01216_01248 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01216 screenB592400Boundary01248 screenB592400Rows01216_01248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 1216 screenB592400Rows01216_01248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows01248_01280 : List CellEndpoint := [
  ⟨4699742,4919672⟩,
  ⟨4699416,4919359⟩,
  ⟨4699089,4919045⟩,
  ⟨4698762,4918732⟩,
  ⟨4698436,4918419⟩,
  ⟨4698110,4918107⟩,
  ⟨4697785,4917794⟩,
  ⟨4697459,4917482⟩,
  ⟨4697134,4917170⟩,
  ⟨4696809,4916859⟩,
  ⟨4696484,4916547⟩,
  ⟨4696160,4916236⟩,
  ⟨4695835,4915925⟩,
  ⟨4695511,4915614⟩,
  ⟨4695188,4915303⟩,
  ⟨4694864,4914993⟩,
  ⟨4694541,4914683⟩,
  ⟨4694218,4914373⟩,
  ⟨4693895,4914063⟩,
  ⟨4693572,4913754⟩,
  ⟨4693250,4913445⟩,
  ⟨4692928,4913136⟩,
  ⟨4692606,4912827⟩,
  ⟨4692284,4912518⟩,
  ⟨4691962,4912210⟩,
  ⟨4691641,4911902⟩,
  ⟨4691320,4911594⟩,
  ⟨4690999,4911286⟩,
  ⟨4690679,4910979⟩,
  ⟨4690359,4910672⟩,
  ⟨4690039,4910365⟩,
  ⟨4689719,4910058⟩
]

theorem screenB592400Block01248_01280 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01248 screenB592400Boundary01280 screenB592400Rows01248_01280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 1248 screenB592400Rows01248_01280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows01280_01312 : List CellEndpoint := [
  ⟨4689399,4909752⟩,
  ⟨4689080,4909445⟩,
  ⟨4688761,4909139⟩,
  ⟨4688442,4908833⟩,
  ⟨4688123,4908528⟩,
  ⟨4687804,4908222⟩,
  ⟨4687486,4907917⟩,
  ⟨4687168,4907612⟩,
  ⟨4686850,4907307⟩,
  ⟨4686533,4907003⟩,
  ⟨4686215,4906698⟩,
  ⟨4685898,4906394⟩,
  ⟨4685581,4906090⟩,
  ⟨4685265,4905787⟩,
  ⟨4684948,4905483⟩,
  ⟨4684632,4905180⟩,
  ⟨4684316,4904877⟩,
  ⟨4684000,4904574⟩,
  ⟨4683685,4904272⟩,
  ⟨4683370,4903969⟩,
  ⟨4683054,4903667⟩,
  ⟨4682740,4903365⟩,
  ⟨4682425,4903063⟩,
  ⟨4682110,4902762⟩,
  ⟨4681796,4902461⟩,
  ⟨4681482,4902160⟩,
  ⟨4681169,4901859⟩,
  ⟨4680855,4901558⟩,
  ⟨4680542,4901258⟩,
  ⟨4680229,4900957⟩,
  ⟨4679916,4900657⟩,
  ⟨4679603,4900358⟩
]

theorem screenB592400Block01280_01312 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01280 screenB592400Boundary01312 screenB592400Rows01280_01312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 1280 screenB592400Rows01280_01312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows01312_01344 : List CellEndpoint := [
  ⟨4679291,4900058⟩,
  ⟨4678978,4899759⟩,
  ⟨4678666,4899459⟩,
  ⟨4678355,4899160⟩,
  ⟨4678043,4898862⟩,
  ⟨4677732,4898563⟩,
  ⟨4677420,4898265⟩,
  ⟨4677110,4897967⟩,
  ⟨4676799,4897669⟩,
  ⟨4676488,4897371⟩,
  ⟨4676178,4897073⟩,
  ⟨4675868,4896776⟩,
  ⟨4675558,4896479⟩,
  ⟨4675249,4896182⟩,
  ⟨4674939,4895886⟩,
  ⟨4674630,4895589⟩,
  ⟨4674321,4895293⟩,
  ⟨4674012,4894997⟩,
  ⟨4673704,4894701⟩,
  ⟨4673395,4894405⟩,
  ⟨4673087,4894110⟩,
  ⟨4672779,4893815⟩,
  ⟨4672471,4893520⟩,
  ⟨4672164,4893225⟩,
  ⟨4671857,4892930⟩,
  ⟨4671550,4892636⟩,
  ⟨4671243,4892342⟩,
  ⟨4670936,4892048⟩,
  ⟨4670630,4891754⟩,
  ⟨4670323,4891460⟩,
  ⟨4670017,4891167⟩,
  ⟨4669712,4890874⟩
]

theorem screenB592400Block01312_01344 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01312 screenB592400Boundary01344 screenB592400Rows01312_01344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 1312 screenB592400Rows01312_01344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows01344_01376 : List CellEndpoint := [
  ⟨4669406,4890581⟩,
  ⟨4669101,4890288⟩,
  ⟨4668795,4889995⟩,
  ⟨4668490,4889703⟩,
  ⟨4668186,4889411⟩,
  ⟨4667881,4889119⟩,
  ⟨4667577,4888827⟩,
  ⟨4667273,4888535⟩,
  ⟨4666969,4888244⟩,
  ⟨4666665,4887953⟩,
  ⟨4666361,4887662⟩,
  ⟨4666058,4887371⟩,
  ⟨4665755,4887080⟩,
  ⟨4665452,4886790⟩,
  ⟨4665149,4886500⟩,
  ⟨4664847,4886210⟩,
  ⟨4664544,4885920⟩,
  ⟨4664242,4885630⟩,
  ⟨4663940,4885341⟩,
  ⟨4663639,4885052⟩,
  ⟨4663337,4884763⟩,
  ⟨4663036,4884474⟩,
  ⟨4662735,4884185⟩,
  ⟨4662434,4883897⟩,
  ⟨4662133,4883609⟩,
  ⟨4661833,4883321⟩,
  ⟨4661533,4883033⟩,
  ⟨4661232,4882745⟩,
  ⟨4660933,4882458⟩,
  ⟨4660633,4882170⟩,
  ⟨4660333,4881883⟩,
  ⟨4660034,4881596⟩
]

theorem screenB592400Block01344_01376 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01344 screenB592400Boundary01376 screenB592400Rows01344_01376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 1344 screenB592400Rows01344_01376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows01376_01408 : List CellEndpoint := [
  ⟨4659735,4881310⟩,
  ⟨4659436,4881023⟩,
  ⟨4659138,4880737⟩,
  ⟨4658839,4880451⟩,
  ⟨4658541,4880165⟩,
  ⟨4658243,4879879⟩,
  ⟨4657945,4879594⟩,
  ⟨4657647,4879308⟩,
  ⟨4657350,4879023⟩,
  ⟨4657052,4878738⟩,
  ⟨4656755,4878454⟩,
  ⟨4656458,4878169⟩,
  ⟨4656162,4877885⟩,
  ⟨4655865,4877600⟩,
  ⟨4655569,4877316⟩,
  ⟨4655273,4877033⟩,
  ⟨4654977,4876749⟩,
  ⟨4654681,4876465⟩,
  ⟨4654386,4876182⟩,
  ⟨4654090,4875899⟩,
  ⟨4653795,4875616⟩,
  ⟨4653500,4875334⟩,
  ⟨4653205,4875051⟩,
  ⟨4652911,4874769⟩,
  ⟨4652616,4874487⟩,
  ⟨4652322,4874205⟩,
  ⟨4652028,4873923⟩,
  ⟨4651735,4873641⟩,
  ⟨4651441,4873360⟩,
  ⟨4651148,4873079⟩,
  ⟨4650854,4872798⟩,
  ⟨4650561,4872517⟩
]

theorem screenB592400Block01376_01408 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01376 screenB592400Boundary01408 screenB592400Rows01376_01408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 1376 screenB592400Rows01376_01408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows01408_01440 : List CellEndpoint := [
  ⟨4650268,4872236⟩,
  ⟨4649976,4871956⟩,
  ⟨4649683,4871675⟩,
  ⟨4649391,4871395⟩,
  ⟨4649099,4871115⟩,
  ⟨4648807,4870836⟩,
  ⟨4648515,4870556⟩,
  ⟨4648224,4870277⟩,
  ⟨4647933,4869998⟩,
  ⟨4647642,4869719⟩,
  ⟨4647351,4869440⟩,
  ⟨4647060,4869161⟩,
  ⟨4646769,4868883⟩,
  ⟨4646479,4868604⟩,
  ⟨4646189,4868326⟩,
  ⟨4645899,4868048⟩,
  ⟨4645609,4867771⟩,
  ⟨4645319,4867493⟩,
  ⟨4645030,4867216⟩,
  ⟨4644741,4866939⟩,
  ⟨4644452,4866662⟩,
  ⟨4644163,4866385⟩,
  ⟨4643874,4866108⟩,
  ⟨4643585,4865832⟩,
  ⟨4643297,4865555⟩,
  ⟨4643009,4865279⟩,
  ⟨4642721,4865003⟩,
  ⟨4642433,4864728⟩,
  ⟨4642146,4864452⟩,
  ⟨4641858,4864177⟩,
  ⟨4641571,4863901⟩,
  ⟨4641284,4863626⟩
]

theorem screenB592400Block01408_01440 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01408 screenB592400Boundary01440 screenB592400Rows01408_01440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 1408 screenB592400Rows01408_01440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows01440_01472 : List CellEndpoint := [
  ⟨4640997,4863351⟩,
  ⟨4640710,4863077⟩,
  ⟨4640424,4862802⟩,
  ⟨4640138,4862528⟩,
  ⟨4639852,4862254⟩,
  ⟨4639566,4861980⟩,
  ⟨4639280,4861706⟩,
  ⟨4638994,4861432⟩,
  ⟨4638709,4861159⟩,
  ⟨4638424,4860885⟩,
  ⟨4638139,4860612⟩,
  ⟨4637854,4860339⟩,
  ⟨4637569,4860067⟩,
  ⟨4637285,4859794⟩,
  ⟨4637000,4859522⟩,
  ⟨4636716,4859249⟩,
  ⟨4636432,4858977⟩,
  ⟨4636148,4858705⟩,
  ⟨4635865,4858434⟩,
  ⟨4635581,4858162⟩,
  ⟨4635298,4857891⟩,
  ⟨4635015,4857619⟩,
  ⟨4634732,4857348⟩,
  ⟨4634449,4857078⟩,
  ⟨4634167,4856807⟩,
  ⟨4633885,4856536⟩,
  ⟨4633602,4856266⟩,
  ⟨4633320,4855996⟩,
  ⟨4633039,4855726⟩,
  ⟨4632757,4855456⟩,
  ⟨4632475,4855186⟩,
  ⟨4632194,4854917⟩
]

theorem screenB592400Block01440_01472 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01440 screenB592400Boundary01472 screenB592400Rows01440_01472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 1440 screenB592400Rows01440_01472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows01472_01504 : List CellEndpoint := [
  ⟨4631913,4854647⟩,
  ⟨4631632,4854378⟩,
  ⟨4631351,4854109⟩,
  ⟨4631071,4853840⟩,
  ⟨4630790,4853572⟩,
  ⟨4630510,4853303⟩,
  ⟨4630230,4853035⟩,
  ⟨4629950,4852767⟩,
  ⟨4629670,4852499⟩,
  ⟨4629391,4852231⟩,
  ⟨4629111,4851963⟩,
  ⟨4628832,4851696⟩,
  ⟨4628553,4851428⟩,
  ⟨4628274,4851161⟩,
  ⟨4627995,4850894⟩,
  ⟨4627717,4850627⟩,
  ⟨4627439,4850361⟩,
  ⟨4627160,4850094⟩,
  ⟨4626882,4849828⟩,
  ⟨4626605,4849562⟩,
  ⟨4626327,4849296⟩,
  ⟨4626049,4849030⟩,
  ⟨4625772,4848764⟩,
  ⟨4625495,4848499⟩,
  ⟨4625218,4848233⟩,
  ⟨4624941,4847968⟩,
  ⟨4624664,4847703⟩,
  ⟨4624388,4847438⟩,
  ⟨4624112,4847173⟩,
  ⟨4623835,4846909⟩,
  ⟨4623559,4846645⟩,
  ⟨4623284,4846380⟩
]

theorem screenB592400Block01472_01504 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01472 screenB592400Boundary01504 screenB592400Rows01472_01504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 1472 screenB592400Rows01472_01504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows01504_01536 : List CellEndpoint := [
  ⟨4623008,4846116⟩,
  ⟨4622733,4845852⟩,
  ⟨4622457,4845589⟩,
  ⟨4622182,4845325⟩,
  ⟨4621907,4845062⟩,
  ⟨4621632,4844799⟩,
  ⟨4621358,4844535⟩,
  ⟨4621083,4844273⟩,
  ⟨4620809,4844010⟩,
  ⟨4620535,4843747⟩,
  ⟨4620261,4843485⟩,
  ⟨4619987,4843222⟩,
  ⟨4619713,4842960⟩,
  ⟨4619440,4842698⟩,
  ⟨4619167,4842437⟩,
  ⟨4618894,4842175⟩,
  ⟨4618621,4841914⟩,
  ⟨4618348,4841652⟩,
  ⟨4618075,4841391⟩,
  ⟨4617803,4841130⟩,
  ⟨4617530,4840869⟩,
  ⟨4617258,4840609⟩,
  ⟨4616986,4840348⟩,
  ⟨4616714,4840088⟩,
  ⟨4616443,4839827⟩,
  ⟨4616171,4839567⟩,
  ⟨4615900,4839307⟩,
  ⟨4615629,4839048⟩,
  ⟨4615358,4838788⟩,
  ⟨4615087,4838529⟩,
  ⟨4614816,4838269⟩,
  ⟨4614546,4838010⟩
]

theorem screenB592400Block01504_01536 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01504 screenB592400Boundary01536 screenB592400Rows01504_01536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 1504 screenB592400Rows01504_01536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows01536_01568 : List CellEndpoint := [
  ⟨4614275,4837751⟩,
  ⟨4614005,4837493⟩,
  ⟨4613735,4837234⟩,
  ⟨4613465,4836975⟩,
  ⟨4613195,4836717⟩,
  ⟨4612926,4836459⟩,
  ⟨4612656,4836201⟩,
  ⟨4612387,4835943⟩,
  ⟨4612118,4835685⟩,
  ⟨4611849,4835428⟩,
  ⟨4611580,4835170⟩,
  ⟨4611312,4834913⟩,
  ⟨4611043,4834656⟩,
  ⟨4610775,4834399⟩,
  ⟨4610507,4834142⟩,
  ⟨4610239,4833886⟩,
  ⟨4609971,4833629⟩,
  ⟨4609703,4833373⟩,
  ⟨4609436,4833117⟩,
  ⟨4609169,4832861⟩,
  ⟨4608901,4832605⟩,
  ⟨4608634,4832349⟩,
  ⟨4608367,4832093⟩,
  ⟨4608101,4831838⟩,
  ⟨4607834,4831583⟩,
  ⟨4607568,4831328⟩,
  ⟨4607302,4831073⟩,
  ⟨4607035,4830818⟩,
  ⟨4606770,4830563⟩,
  ⟨4606504,4830309⟩,
  ⟨4606238,4830054⟩,
  ⟨4605973,4829800⟩
]

theorem screenB592400Block01536_01568 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01536 screenB592400Boundary01568 screenB592400Rows01536_01568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 1536 screenB592400Rows01536_01568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows01568_01600 : List CellEndpoint := [
  ⟨4605707,4829546⟩,
  ⟨4605442,4829292⟩,
  ⟨4605177,4829038⟩,
  ⟨4604912,4828785⟩,
  ⟨4604648,4828531⟩,
  ⟨4604383,4828278⟩,
  ⟨4604119,4828025⟩,
  ⟨4603855,4827772⟩,
  ⟨4603590,4827519⟩,
  ⟨4603327,4827266⟩,
  ⟨4603063,4827013⟩,
  ⟨4602799,4826761⟩,
  ⟨4602536,4826509⟩,
  ⟨4602272,4826257⟩,
  ⟨4602009,4826005⟩,
  ⟨4601746,4825753⟩,
  ⟨4601483,4825501⟩,
  ⟨4601221,4825249⟩,
  ⟨4600958,4824998⟩,
  ⟨4600696,4824747⟩,
  ⟨4600434,4824496⟩,
  ⟨4600171,4824245⟩,
  ⟨4599909,4823994⟩,
  ⟨4599648,4823743⟩,
  ⟨4599386,4823493⟩,
  ⟨4599125,4823242⟩,
  ⟨4598863,4822992⟩,
  ⟨4598602,4822742⟩,
  ⟨4598341,4822492⟩,
  ⟨4598080,4822242⟩,
  ⟨4597819,4821993⟩,
  ⟨4597559,4821743⟩
]

theorem screenB592400Block01568_01600 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01568 screenB592400Boundary01600 screenB592400Rows01568_01600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 1568 screenB592400Rows01568_01600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows01600_01632 : List CellEndpoint := [
  ⟨4597298,4821494⟩,
  ⟨4597038,4821244⟩,
  ⟨4596778,4820995⟩,
  ⟨4596518,4820746⟩,
  ⟨4596258,4820498⟩,
  ⟨4595998,4820249⟩,
  ⟨4595739,4820000⟩,
  ⟨4595479,4819752⟩,
  ⟨4595220,4819504⟩,
  ⟨4594961,4819256⟩,
  ⟨4594702,4819008⟩,
  ⟨4594443,4818760⟩,
  ⟨4594185,4818512⟩,
  ⟨4593926,4818265⟩,
  ⟨4593668,4818017⟩,
  ⟨4593409,4817770⟩,
  ⟨4593151,4817523⟩,
  ⟨4592893,4817276⟩,
  ⟨4592636,4817029⟩,
  ⟨4592378,4816783⟩,
  ⟨4592121,4816536⟩,
  ⟨4591863,4816290⟩,
  ⟨4591606,4816044⟩,
  ⟨4591349,4815797⟩,
  ⟨4591092,4815551⟩,
  ⟨4590835,4815306⟩,
  ⟨4590579,4815060⟩,
  ⟨4590322,4814814⟩,
  ⟨4590066,4814569⟩,
  ⟨4589810,4814324⟩,
  ⟨4589554,4814079⟩,
  ⟨4589298,4813834⟩
]

theorem screenB592400Block01600_01632 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01600 screenB592400Boundary01632 screenB592400Rows01600_01632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 1600 screenB592400Rows01600_01632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows01632_01664 : List CellEndpoint := [
  ⟨4589042,4813589⟩,
  ⟨4588786,4813344⟩,
  ⟨4588531,4813099⟩,
  ⟨4588275,4812855⟩,
  ⟨4588020,4812611⟩,
  ⟨4587765,4812367⟩,
  ⟨4587510,4812123⟩,
  ⟨4587256,4811879⟩,
  ⟨4587001,4811635⟩,
  ⟨4586746,4811391⟩,
  ⟨4586492,4811148⟩,
  ⟨4586238,4810904⟩,
  ⟨4585984,4810661⟩,
  ⟨4585730,4810418⟩,
  ⟨4585476,4810175⟩,
  ⟨4585223,4809932⟩,
  ⟨4584969,4809690⟩,
  ⟨4584716,4809447⟩,
  ⟨4584463,4809205⟩,
  ⟨4584210,4808963⟩,
  ⟨4583957,4808720⟩,
  ⟨4583704,4808479⟩,
  ⟨4583451,4808237⟩,
  ⟨4583199,4807995⟩,
  ⟨4582946,4807753⟩,
  ⟨4582694,4807512⟩,
  ⟨4582442,4807271⟩,
  ⟨4582190,4807029⟩,
  ⟨4581938,4806788⟩,
  ⟨4581687,4806548⟩,
  ⟨4581435,4806307⟩,
  ⟨4581184,4806066⟩
]

theorem screenB592400Block01632_01664 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01632 screenB592400Boundary01664 screenB592400Rows01632_01664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 1632 screenB592400Rows01632_01664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows01664_01696 : List CellEndpoint := [
  ⟨4580932,4805826⟩,
  ⟨4580681,4805585⟩,
  ⟨4580430,4805345⟩,
  ⟨4580179,4805105⟩,
  ⟨4579929,4804865⟩,
  ⟨4579678,4804625⟩,
  ⟨4579428,4804385⟩,
  ⟨4579177,4804146⟩,
  ⟨4578927,4803906⟩,
  ⟨4578677,4803667⟩,
  ⟨4578427,4803428⟩,
  ⟨4578178,4803189⟩,
  ⟨4577928,4802950⟩,
  ⟨4577679,4802711⟩,
  ⟨4577429,4802472⟩,
  ⟨4577180,4802234⟩,
  ⟨4576931,4801996⟩,
  ⟨4576682,4801757⟩,
  ⟨4576433,4801519⟩,
  ⟨4576185,4801281⟩,
  ⟨4575936,4801043⟩,
  ⟨4575688,4800806⟩,
  ⟨4575439,4800568⟩,
  ⟨4575191,4800330⟩,
  ⟨4574943,4800093⟩,
  ⟨4574696,4799856⟩,
  ⟨4574448,4799619⟩,
  ⟨4574200,4799382⟩,
  ⟨4573953,4799145⟩,
  ⟨4573706,4798908⟩,
  ⟨4573458,4798672⟩,
  ⟨4573211,4798435⟩
]

theorem screenB592400Block01664_01696 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01664 screenB592400Boundary01696 screenB592400Rows01664_01696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 1664 screenB592400Rows01664_01696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows01696_01728 : List CellEndpoint := [
  ⟨4572964,4798199⟩,
  ⟨4572718,4797963⟩,
  ⟨4572471,4797727⟩,
  ⟨4572224,4797491⟩,
  ⟨4571978,4797255⟩,
  ⟨4571732,4797019⟩,
  ⟨4571486,4796784⟩,
  ⟨4571240,4796548⟩,
  ⟨4570994,4796313⟩,
  ⟨4570748,4796078⟩,
  ⟨4570503,4795843⟩,
  ⟨4570257,4795608⟩,
  ⟨4570012,4795373⟩,
  ⟨4569767,4795139⟩,
  ⟨4569522,4794904⟩,
  ⟨4569277,4794670⟩,
  ⟨4569032,4794435⟩,
  ⟨4568787,4794201⟩,
  ⟨4568543,4793967⟩,
  ⟨4568298,4793733⟩,
  ⟨4568054,4793500⟩,
  ⟨4567810,4793266⟩,
  ⟨4567566,4793032⟩,
  ⟨4567322,4792799⟩,
  ⟨4567078,4792566⟩,
  ⟨4566835,4792333⟩,
  ⟨4566591,4792100⟩,
  ⟨4566348,4791867⟩,
  ⟨4566104,4791634⟩,
  ⟨4565861,4791401⟩,
  ⟨4565618,4791169⟩,
  ⟨4565375,4790936⟩
]

theorem screenB592400Block01696_01728 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01696 screenB592400Boundary01728 screenB592400Rows01696_01728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 1696 screenB592400Rows01696_01728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows01728_01760 : List CellEndpoint := [
  ⟨4565133,4790704⟩,
  ⟨4564890,4790472⟩,
  ⟨4564648,4790240⟩,
  ⟨4564405,4790008⟩,
  ⟨4564163,4789776⟩,
  ⟨4563921,4789545⟩,
  ⟨4563679,4789313⟩,
  ⟨4563437,4789082⟩,
  ⟨4563196,4788850⟩,
  ⟨4562954,4788619⟩,
  ⟨4562713,4788388⟩,
  ⟨4562471,4788157⟩,
  ⟨4562230,4787926⟩,
  ⟨4561989,4787696⟩,
  ⟨4561748,4787465⟩,
  ⟨4561507,4787235⟩,
  ⟨4561267,4787004⟩,
  ⟨4561026,4786774⟩,
  ⟨4560786,4786544⟩,
  ⟨4560545,4786314⟩,
  ⟨4560305,4786084⟩,
  ⟨4560065,4785855⟩,
  ⟨4559825,4785625⟩,
  ⟨4559585,4785396⟩,
  ⟨4559346,4785166⟩,
  ⟨4559106,4784937⟩,
  ⟨4558867,4784708⟩,
  ⟨4558627,4784479⟩,
  ⟨4558388,4784250⟩,
  ⟨4558149,4784021⟩,
  ⟨4557910,4783793⟩,
  ⟨4557671,4783564⟩
]

theorem screenB592400Block01728_01760 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01728 screenB592400Boundary01760 screenB592400Rows01728_01760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 1728 screenB592400Rows01728_01760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows01760_01792 : List CellEndpoint := [
  ⟨4557433,4783336⟩,
  ⟨4557194,4783108⟩,
  ⟨4556956,4782880⟩,
  ⟨4556717,4782652⟩,
  ⟨4556479,4782424⟩,
  ⟨4556241,4782196⟩,
  ⟨4556003,4781968⟩,
  ⟨4555765,4781741⟩,
  ⟨4555528,4781513⟩,
  ⟨4555290,4781286⟩,
  ⟨4555053,4781059⟩,
  ⟨4554815,4780832⟩,
  ⟨4554578,4780605⟩,
  ⟨4554341,4780378⟩,
  ⟨4554104,4780151⟩,
  ⟨4553867,4779925⟩,
  ⟨4553631,4779698⟩,
  ⟨4553394,4779472⟩,
  ⟨4553158,4779246⟩,
  ⟨4552921,4779019⟩,
  ⟨4552685,4778793⟩,
  ⟨4552449,4778568⟩,
  ⟨4552213,4778342⟩,
  ⟨4551977,4778116⟩,
  ⟨4551741,4777891⟩,
  ⟨4551506,4777665⟩,
  ⟨4551270,4777440⟩,
  ⟨4551035,4777215⟩,
  ⟨4550800,4776990⟩,
  ⟨4550564,4776765⟩,
  ⟨4550329,4776540⟩,
  ⟨4550094,4776315⟩
]

theorem screenB592400Block01760_01792 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01760 screenB592400Boundary01792 screenB592400Rows01760_01792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 1760 screenB592400Rows01760_01792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows01792_01824 : List CellEndpoint := [
  ⟨4549860,4776090⟩,
  ⟨4549625,4775866⟩,
  ⟨4549390,4775642⟩,
  ⟨4549156,4775417⟩,
  ⟨4548922,4775193⟩,
  ⟨4548688,4774969⟩,
  ⟨4548454,4774745⟩,
  ⟨4548220,4774521⟩,
  ⟨4547986,4774298⟩,
  ⟨4547752,4774074⟩,
  ⟨4547518,4773851⟩,
  ⟨4547285,4773627⟩,
  ⟨4547052,4773404⟩,
  ⟨4546818,4773181⟩,
  ⟨4546585,4772958⟩,
  ⟨4546352,4772735⟩,
  ⟨4546119,4772512⟩,
  ⟨4545887,4772290⟩,
  ⟨4545654,4772067⟩,
  ⟨4545421,4771845⟩,
  ⟨4545189,4771622⟩,
  ⟨4544957,4771400⟩,
  ⟨4544725,4771178⟩,
  ⟨4544493,4770956⟩,
  ⟨4544261,4770734⟩,
  ⟨4544029,4770512⟩,
  ⟨4543797,4770291⟩,
  ⟨4543565,4770069⟩,
  ⟨4543334,4769848⟩,
  ⟨4543103,4769627⟩,
  ⟨4542871,4769405⟩,
  ⟨4542640,4769184⟩
]

theorem screenB592400Block01792_01824 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01792 screenB592400Boundary01824 screenB592400Rows01792_01824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 1792 screenB592400Rows01792_01824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows01824_01856 : List CellEndpoint := [
  ⟨4542409,4768963⟩,
  ⟨4542178,4768742⟩,
  ⟨4541948,4768522⟩,
  ⟨4541717,4768301⟩,
  ⟨4541486,4768080⟩,
  ⟨4541256,4767860⟩,
  ⟨4541026,4767640⟩,
  ⟨4540795,4767420⟩,
  ⟨4540565,4767199⟩,
  ⟨4540335,4766979⟩,
  ⟨4540106,4766760⟩,
  ⟨4539876,4766540⟩,
  ⟨4539646,4766320⟩,
  ⟨4539417,4766101⟩,
  ⟨4539187,4765881⟩,
  ⟨4538958,4765662⟩,
  ⟨4538729,4765443⟩,
  ⟨4538500,4765224⟩,
  ⟨4538271,4765005⟩,
  ⟨4538042,4764786⟩,
  ⟨4537813,4764567⟩,
  ⟨4537585,4764348⟩,
  ⟨4537356,4764130⟩,
  ⟨4537128,4763911⟩,
  ⟨4536899,4763693⟩,
  ⟨4536671,4763475⟩,
  ⟨4536443,4763257⟩,
  ⟨4536215,4763039⟩,
  ⟨4535988,4762821⟩,
  ⟨4535760,4762603⟩,
  ⟨4535532,4762385⟩,
  ⟨4535305,4762168⟩
]

theorem screenB592400Block01824_01856 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01824 screenB592400Boundary01856 screenB592400Rows01824_01856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 1824 screenB592400Rows01824_01856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows01856_01888 : List CellEndpoint := [
  ⟨4535077,4761950⟩,
  ⟨4534850,4761733⟩,
  ⟨4534623,4761516⟩,
  ⟨4534396,4761299⟩,
  ⟨4534169,4761082⟩,
  ⟨4533942,4760865⟩,
  ⟨4533716,4760648⟩,
  ⟨4533489,4760431⟩,
  ⟨4533262,4760215⟩,
  ⟨4533036,4759998⟩,
  ⟨4532810,4759782⟩,
  ⟨4532584,4759565⟩,
  ⟨4532358,4759349⟩,
  ⟨4532132,4759133⟩,
  ⟨4531906,4758917⟩,
  ⟨4531680,4758701⟩,
  ⟨4531455,4758486⟩,
  ⟨4531229,4758270⟩,
  ⟨4531004,4758054⟩,
  ⟨4530779,4757839⟩,
  ⟨4530553,4757624⟩,
  ⟨4530328,4757408⟩,
  ⟨4530103,4757193⟩,
  ⟨4529879,4756978⟩,
  ⟨4529654,4756763⟩,
  ⟨4529429,4756549⟩,
  ⟨4529205,4756334⟩,
  ⟨4528980,4756119⟩,
  ⟨4528756,4755905⟩,
  ⟨4528532,4755691⟩,
  ⟨4528308,4755476⟩,
  ⟨4528084,4755262⟩
]

theorem screenB592400Block01856_01888 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01856 screenB592400Boundary01888 screenB592400Rows01856_01888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 1856 screenB592400Rows01856_01888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows01888_01920 : List CellEndpoint := [
  ⟨4527860,4755048⟩,
  ⟨4527636,4754834⟩,
  ⟨4527413,4754620⟩,
  ⟨4527189,4754406⟩,
  ⟨4526966,4754193⟩,
  ⟨4526743,4753979⟩,
  ⟨4526519,4753766⟩,
  ⟨4526296,4753553⟩,
  ⟨4526073,4753339⟩,
  ⟨4525850,4753126⟩,
  ⟨4525628,4752913⟩,
  ⟨4525405,4752700⟩,
  ⟨4525182,4752487⟩,
  ⟨4524960,4752275⟩,
  ⟨4524738,4752062⟩,
  ⟨4524515,4751850⟩,
  ⟨4524293,4751637⟩,
  ⟨4524071,4751425⟩,
  ⟨4523849,4751213⟩,
  ⟨4523628,4751001⟩,
  ⟨4523406,4750789⟩,
  ⟨4523184,4750577⟩,
  ⟨4522963,4750365⟩,
  ⟨4522741,4750153⟩,
  ⟨4522520,4749942⟩,
  ⟨4522299,4749730⟩,
  ⟨4522078,4749519⟩,
  ⟨4521857,4749307⟩,
  ⟨4521636,4749096⟩,
  ⟨4521415,4748885⟩,
  ⟨4521195,4748674⟩,
  ⟨4520974,4748463⟩
]

theorem screenB592400Block01888_01920 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01888 screenB592400Boundary01920 screenB592400Rows01888_01920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 1888 screenB592400Rows01888_01920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows01920_01952 : List CellEndpoint := [
  ⟨4520754,4748253⟩,
  ⟨4520533,4748042⟩,
  ⟨4520313,4747831⟩,
  ⟨4520093,4747621⟩,
  ⟨4519873,4747411⟩,
  ⟨4519653,4747200⟩,
  ⟨4519433,4746990⟩,
  ⟨4519214,4746780⟩,
  ⟨4518994,4746570⟩,
  ⟨4518775,4746360⟩,
  ⟨4518555,4746150⟩,
  ⟨4518336,4745941⟩,
  ⟨4518117,4745731⟩,
  ⟨4517898,4745522⟩,
  ⟨4517679,4745312⟩,
  ⟨4517460,4745103⟩,
  ⟨4517241,4744894⟩,
  ⟨4517022,4744685⟩,
  ⟨4516804,4744476⟩,
  ⟨4516585,4744267⟩,
  ⟨4516367,4744058⟩,
  ⟨4516149,4743850⟩,
  ⟨4515931,4743641⟩,
  ⟨4515713,4743433⟩,
  ⟨4515495,4743224⟩,
  ⟨4515277,4743016⟩,
  ⟨4515059,4742808⟩,
  ⟨4514841,4742600⟩,
  ⟨4514624,4742392⟩,
  ⟨4514407,4742184⟩,
  ⟨4514189,4741976⟩,
  ⟨4513972,4741768⟩
]

theorem screenB592400Block01920_01952 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01920 screenB592400Boundary01952 screenB592400Rows01920_01952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 1920 screenB592400Rows01920_01952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows01952_01984 : List CellEndpoint := [
  ⟨4513755,4741561⟩,
  ⟨4513538,4741353⟩,
  ⟨4513321,4741146⟩,
  ⟨4513104,4740939⟩,
  ⟨4512887,4740731⟩,
  ⟨4512671,4740524⟩,
  ⟨4512454,4740317⟩,
  ⟨4512238,4740110⟩,
  ⟨4512021,4739904⟩,
  ⟨4511805,4739697⟩,
  ⟨4511589,4739490⟩,
  ⟨4511373,4739284⟩,
  ⟨4511157,4739077⟩,
  ⟨4510941,4738871⟩,
  ⟨4510726,4738665⟩,
  ⟨4510510,4738459⟩,
  ⟨4510295,4738253⟩,
  ⟨4510079,4738047⟩,
  ⟨4509864,4737841⟩,
  ⟨4509649,4737635⟩,
  ⟨4509433,4737429⟩,
  ⟨4509218,4737224⟩,
  ⟨4509004,4737018⟩,
  ⟨4508789,4736813⟩,
  ⟨4508574,4736608⟩,
  ⟨4508359,4736403⟩,
  ⟨4508145,4736198⟩,
  ⟨4507930,4735993⟩,
  ⟨4507716,4735788⟩,
  ⟨4507502,4735583⟩,
  ⟨4507288,4735378⟩,
  ⟨4507074,4735174⟩
]

theorem screenB592400Block01952_01984 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01952 screenB592400Boundary01984 screenB592400Rows01952_01984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 1952 screenB592400Rows01952_01984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows01984_02016 : List CellEndpoint := [
  ⟨4506860,4734969⟩,
  ⟨4506646,4734765⟩,
  ⟨4506432,4734560⟩,
  ⟨4506219,4734356⟩,
  ⟨4506005,4734152⟩,
  ⟨4505792,4733948⟩,
  ⟨4505578,4733744⟩,
  ⟨4505365,4733540⟩,
  ⟨4505152,4733337⟩,
  ⟨4504939,4733133⟩,
  ⟨4504726,4732929⟩,
  ⟨4504513,4732726⟩,
  ⟨4504300,4732523⟩,
  ⟨4504088,4732319⟩,
  ⟨4503875,4732116⟩,
  ⟨4503663,4731913⟩,
  ⟨4503450,4731710⟩,
  ⟨4503238,4731507⟩,
  ⟨4503026,4731304⟩,
  ⟨4502814,4731102⟩,
  ⟨4502602,4730899⟩,
  ⟨4502390,4730696⟩,
  ⟨4502178,4730494⟩,
  ⟨4501967,4730292⟩,
  ⟨4501755,4730089⟩,
  ⟨4501543,4729887⟩,
  ⟨4501332,4729685⟩,
  ⟨4501121,4729483⟩,
  ⟨4500910,4729281⟩,
  ⟨4500698,4729080⟩,
  ⟨4500487,4728878⟩,
  ⟨4500276,4728676⟩
]

theorem screenB592400Block01984_02016 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01984 screenB592400Boundary02016 screenB592400Rows01984_02016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 1984 screenB592400Rows01984_02016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows02016_02048 : List CellEndpoint := [
  ⟨4500066,4728475⟩,
  ⟨4499855,4728273⟩,
  ⟨4499644,4728072⟩,
  ⟨4499434,4727871⟩,
  ⟨4499223,4727670⟩,
  ⟨4499013,4727469⟩,
  ⟨4498803,4727268⟩,
  ⟨4498593,4727067⟩,
  ⟨4498382,4726866⟩,
  ⟨4498173,4726665⟩,
  ⟨4497963,4726465⟩,
  ⟨4497753,4726264⟩,
  ⟨4497543,4726064⟩,
  ⟨4497334,4725863⟩,
  ⟨4497124,4725663⟩,
  ⟨4496915,4725463⟩,
  ⟨4496705,4725263⟩,
  ⟨4496496,4725063⟩,
  ⟨4496287,4724863⟩,
  ⟨4496078,4724663⟩,
  ⟨4495869,4724464⟩,
  ⟨4495660,4724264⟩,
  ⟨4495452,4724065⟩,
  ⟨4495243,4723865⟩,
  ⟨4495034,4723666⟩,
  ⟨4494826,4723467⟩,
  ⟨4494617,4723267⟩,
  ⟨4494409,4723068⟩,
  ⟨4494201,4722869⟩,
  ⟨4493993,4722671⟩,
  ⟨4493785,4722472⟩,
  ⟨4493577,4722273⟩
]

theorem screenB592400Block02016_02048 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02016 screenB592400Boundary02048 screenB592400Rows02016_02048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 2016 screenB592400Rows02016_02048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows01024_01088 : List CellEndpoint := screenB592400Rows01024_01056++screenB592400Rows01056_01088
theorem screenB592400Block01024_01088 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01024 screenB592400Boundary01088 screenB592400Rows01024_01088 :=
  screenB592400Block01024_01056.append screenB592400Block01056_01088

def screenB592400Rows01088_01152 : List CellEndpoint := screenB592400Rows01088_01120++screenB592400Rows01120_01152
theorem screenB592400Block01088_01152 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01088 screenB592400Boundary01152 screenB592400Rows01088_01152 :=
  screenB592400Block01088_01120.append screenB592400Block01120_01152

def screenB592400Rows01024_01152 : List CellEndpoint := screenB592400Rows01024_01088++screenB592400Rows01088_01152
theorem screenB592400Block01024_01152 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01024 screenB592400Boundary01152 screenB592400Rows01024_01152 :=
  screenB592400Block01024_01088.append screenB592400Block01088_01152

def screenB592400Rows01152_01216 : List CellEndpoint := screenB592400Rows01152_01184++screenB592400Rows01184_01216
theorem screenB592400Block01152_01216 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01152 screenB592400Boundary01216 screenB592400Rows01152_01216 :=
  screenB592400Block01152_01184.append screenB592400Block01184_01216

def screenB592400Rows01216_01280 : List CellEndpoint := screenB592400Rows01216_01248++screenB592400Rows01248_01280
theorem screenB592400Block01216_01280 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01216 screenB592400Boundary01280 screenB592400Rows01216_01280 :=
  screenB592400Block01216_01248.append screenB592400Block01248_01280

def screenB592400Rows01152_01280 : List CellEndpoint := screenB592400Rows01152_01216++screenB592400Rows01216_01280
theorem screenB592400Block01152_01280 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01152 screenB592400Boundary01280 screenB592400Rows01152_01280 :=
  screenB592400Block01152_01216.append screenB592400Block01216_01280

def screenB592400Rows01024_01280 : List CellEndpoint := screenB592400Rows01024_01152++screenB592400Rows01152_01280
theorem screenB592400Block01024_01280 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01024 screenB592400Boundary01280 screenB592400Rows01024_01280 :=
  screenB592400Block01024_01152.append screenB592400Block01152_01280

def screenB592400Rows01280_01344 : List CellEndpoint := screenB592400Rows01280_01312++screenB592400Rows01312_01344
theorem screenB592400Block01280_01344 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01280 screenB592400Boundary01344 screenB592400Rows01280_01344 :=
  screenB592400Block01280_01312.append screenB592400Block01312_01344

def screenB592400Rows01344_01408 : List CellEndpoint := screenB592400Rows01344_01376++screenB592400Rows01376_01408
theorem screenB592400Block01344_01408 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01344 screenB592400Boundary01408 screenB592400Rows01344_01408 :=
  screenB592400Block01344_01376.append screenB592400Block01376_01408

def screenB592400Rows01280_01408 : List CellEndpoint := screenB592400Rows01280_01344++screenB592400Rows01344_01408
theorem screenB592400Block01280_01408 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01280 screenB592400Boundary01408 screenB592400Rows01280_01408 :=
  screenB592400Block01280_01344.append screenB592400Block01344_01408

def screenB592400Rows01408_01472 : List CellEndpoint := screenB592400Rows01408_01440++screenB592400Rows01440_01472
theorem screenB592400Block01408_01472 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01408 screenB592400Boundary01472 screenB592400Rows01408_01472 :=
  screenB592400Block01408_01440.append screenB592400Block01440_01472

def screenB592400Rows01472_01536 : List CellEndpoint := screenB592400Rows01472_01504++screenB592400Rows01504_01536
theorem screenB592400Block01472_01536 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01472 screenB592400Boundary01536 screenB592400Rows01472_01536 :=
  screenB592400Block01472_01504.append screenB592400Block01504_01536

def screenB592400Rows01408_01536 : List CellEndpoint := screenB592400Rows01408_01472++screenB592400Rows01472_01536
theorem screenB592400Block01408_01536 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01408 screenB592400Boundary01536 screenB592400Rows01408_01536 :=
  screenB592400Block01408_01472.append screenB592400Block01472_01536

def screenB592400Rows01280_01536 : List CellEndpoint := screenB592400Rows01280_01408++screenB592400Rows01408_01536
theorem screenB592400Block01280_01536 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01280 screenB592400Boundary01536 screenB592400Rows01280_01536 :=
  screenB592400Block01280_01408.append screenB592400Block01408_01536

def screenB592400Rows01024_01536 : List CellEndpoint := screenB592400Rows01024_01280++screenB592400Rows01280_01536
theorem screenB592400Block01024_01536 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01024 screenB592400Boundary01536 screenB592400Rows01024_01536 :=
  screenB592400Block01024_01280.append screenB592400Block01280_01536

def screenB592400Rows01536_01600 : List CellEndpoint := screenB592400Rows01536_01568++screenB592400Rows01568_01600
theorem screenB592400Block01536_01600 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01536 screenB592400Boundary01600 screenB592400Rows01536_01600 :=
  screenB592400Block01536_01568.append screenB592400Block01568_01600

def screenB592400Rows01600_01664 : List CellEndpoint := screenB592400Rows01600_01632++screenB592400Rows01632_01664
theorem screenB592400Block01600_01664 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01600 screenB592400Boundary01664 screenB592400Rows01600_01664 :=
  screenB592400Block01600_01632.append screenB592400Block01632_01664

def screenB592400Rows01536_01664 : List CellEndpoint := screenB592400Rows01536_01600++screenB592400Rows01600_01664
theorem screenB592400Block01536_01664 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01536 screenB592400Boundary01664 screenB592400Rows01536_01664 :=
  screenB592400Block01536_01600.append screenB592400Block01600_01664

def screenB592400Rows01664_01728 : List CellEndpoint := screenB592400Rows01664_01696++screenB592400Rows01696_01728
theorem screenB592400Block01664_01728 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01664 screenB592400Boundary01728 screenB592400Rows01664_01728 :=
  screenB592400Block01664_01696.append screenB592400Block01696_01728

def screenB592400Rows01728_01792 : List CellEndpoint := screenB592400Rows01728_01760++screenB592400Rows01760_01792
theorem screenB592400Block01728_01792 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01728 screenB592400Boundary01792 screenB592400Rows01728_01792 :=
  screenB592400Block01728_01760.append screenB592400Block01760_01792

def screenB592400Rows01664_01792 : List CellEndpoint := screenB592400Rows01664_01728++screenB592400Rows01728_01792
theorem screenB592400Block01664_01792 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01664 screenB592400Boundary01792 screenB592400Rows01664_01792 :=
  screenB592400Block01664_01728.append screenB592400Block01728_01792

def screenB592400Rows01536_01792 : List CellEndpoint := screenB592400Rows01536_01664++screenB592400Rows01664_01792
theorem screenB592400Block01536_01792 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01536 screenB592400Boundary01792 screenB592400Rows01536_01792 :=
  screenB592400Block01536_01664.append screenB592400Block01664_01792

def screenB592400Rows01792_01856 : List CellEndpoint := screenB592400Rows01792_01824++screenB592400Rows01824_01856
theorem screenB592400Block01792_01856 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01792 screenB592400Boundary01856 screenB592400Rows01792_01856 :=
  screenB592400Block01792_01824.append screenB592400Block01824_01856

def screenB592400Rows01856_01920 : List CellEndpoint := screenB592400Rows01856_01888++screenB592400Rows01888_01920
theorem screenB592400Block01856_01920 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01856 screenB592400Boundary01920 screenB592400Rows01856_01920 :=
  screenB592400Block01856_01888.append screenB592400Block01888_01920

def screenB592400Rows01792_01920 : List CellEndpoint := screenB592400Rows01792_01856++screenB592400Rows01856_01920
theorem screenB592400Block01792_01920 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01792 screenB592400Boundary01920 screenB592400Rows01792_01920 :=
  screenB592400Block01792_01856.append screenB592400Block01856_01920

def screenB592400Rows01920_01984 : List CellEndpoint := screenB592400Rows01920_01952++screenB592400Rows01952_01984
theorem screenB592400Block01920_01984 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01920 screenB592400Boundary01984 screenB592400Rows01920_01984 :=
  screenB592400Block01920_01952.append screenB592400Block01952_01984

def screenB592400Rows01984_02048 : List CellEndpoint := screenB592400Rows01984_02016++screenB592400Rows02016_02048
theorem screenB592400Block01984_02048 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01984 screenB592400Boundary02048 screenB592400Rows01984_02048 :=
  screenB592400Block01984_02016.append screenB592400Block02016_02048

def screenB592400Rows01920_02048 : List CellEndpoint := screenB592400Rows01920_01984++screenB592400Rows01984_02048
theorem screenB592400Block01920_02048 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01920 screenB592400Boundary02048 screenB592400Rows01920_02048 :=
  screenB592400Block01920_01984.append screenB592400Block01984_02048

def screenB592400Rows01792_02048 : List CellEndpoint := screenB592400Rows01792_01920++screenB592400Rows01920_02048
theorem screenB592400Block01792_02048 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01792 screenB592400Boundary02048 screenB592400Rows01792_02048 :=
  screenB592400Block01792_01920.append screenB592400Block01920_02048

def screenB592400Rows01536_02048 : List CellEndpoint := screenB592400Rows01536_01792++screenB592400Rows01792_02048
theorem screenB592400Block01536_02048 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01536 screenB592400Boundary02048 screenB592400Rows01536_02048 :=
  screenB592400Block01536_01792.append screenB592400Block01792_02048

def screenB592400Rows01024_02048 : List CellEndpoint := screenB592400Rows01024_01536++screenB592400Rows01536_02048
theorem screenB592400Block01024_02048 : GridCertificateBlock screenB592400Parameters screenB592400Boundary01024 screenB592400Boundary02048 screenB592400Rows01024_02048 :=
  screenB592400Block01024_01536.append screenB592400Block01536_02048

end V8.RealModel.ScreenGrid
