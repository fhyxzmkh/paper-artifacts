import V8Math.ScreenB558500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB558500Rows01024_01056 : List CellEndpoint := [
  ⟨4767871,4985072⟩,
  ⟨4767478,4984695⟩,
  ⟨4767086,4984318⟩,
  ⟨4766693,4983941⟩,
  ⟨4766301,4983565⟩,
  ⟨4765910,4983189⟩,
  ⟨4765518,4982813⟩,
  ⟨4765127,4982437⟩,
  ⟨4764737,4982062⟩,
  ⟨4764347,4981688⟩,
  ⟨4763957,4981313⟩,
  ⟨4763567,4980939⟩,
  ⟨4763178,4980565⟩,
  ⟨4762789,4980192⟩,
  ⟨4762401,4979819⟩,
  ⟨4762013,4979446⟩,
  ⟨4761625,4979074⟩,
  ⟨4761237,4978702⟩,
  ⟨4760850,4978330⟩,
  ⟨4760463,4977959⟩,
  ⟨4760077,4977587⟩,
  ⟨4759691,4977217⟩,
  ⟨4759305,4976846⟩,
  ⟨4758920,4976476⟩,
  ⟨4758535,4976106⟩,
  ⟨4758150,4975737⟩,
  ⟨4757765,4975368⟩,
  ⟨4757381,4974999⟩,
  ⟨4756998,4974631⟩,
  ⟨4756614,4974262⟩,
  ⟨4756231,4973895⟩,
  ⟨4755848,4973527⟩
]

theorem screenB558500Block01024_01056 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01024 screenB558500Boundary01056 screenB558500Rows01024_01056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 1024 screenB558500Rows01024_01056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows01056_01088 : List CellEndpoint := [
  ⟨4755466,4973160⟩,
  ⟨4755084,4972793⟩,
  ⟨4754702,4972427⟩,
  ⟨4754321,4972060⟩,
  ⟨4753940,4971695⟩,
  ⟨4753559,4971329⟩,
  ⟨4753179,4970964⟩,
  ⟨4752799,4970599⟩,
  ⟨4752419,4970234⟩,
  ⟨4752039,4969870⟩,
  ⟨4751660,4969506⟩,
  ⟨4751282,4969142⟩,
  ⟨4750903,4968779⟩,
  ⟨4750525,4968416⟩,
  ⟨4750147,4968053⟩,
  ⟨4749770,4967691⟩,
  ⟨4749393,4967329⟩,
  ⟨4749016,4966967⟩,
  ⟨4748639,4966606⟩,
  ⟨4748263,4966244⟩,
  ⟨4747887,4965884⟩,
  ⟨4747512,4965523⟩,
  ⟨4747137,4965163⟩,
  ⟨4746762,4964803⟩,
  ⟨4746387,4964443⟩,
  ⟨4746013,4964084⟩,
  ⟨4745639,4963725⟩,
  ⟨4745265,4963366⟩,
  ⟨4744892,4963008⟩,
  ⟨4744519,4962650⟩,
  ⟨4744146,4962292⟩,
  ⟨4743774,4961935⟩
]

theorem screenB558500Block01056_01088 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01056 screenB558500Boundary01088 screenB558500Rows01056_01088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 1056 screenB558500Rows01056_01088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows01088_01120 : List CellEndpoint := [
  ⟨4743402,4961578⟩,
  ⟨4743030,4961221⟩,
  ⟨4742659,4960864⟩,
  ⟨4742288,4960508⟩,
  ⟨4741917,4960152⟩,
  ⟨4741547,4959797⟩,
  ⟨4741176,4959441⟩,
  ⟨4740807,4959086⟩,
  ⟨4740437,4958732⟩,
  ⟨4740068,4958377⟩,
  ⟨4739699,4958023⟩,
  ⟨4739330,4957669⟩,
  ⟨4738962,4957316⟩,
  ⟨4738594,4956962⟩,
  ⟨4738226,4956610⟩,
  ⟨4737859,4956257⟩,
  ⟨4737492,4955905⟩,
  ⟨4737125,4955553⟩,
  ⟨4736759,4955201⟩,
  ⟨4736393,4954849⟩,
  ⟨4736027,4954498⟩,
  ⟨4735661,4954147⟩,
  ⟨4735296,4953797⟩,
  ⟨4734931,4953446⟩,
  ⟨4734566,4953096⟩,
  ⟨4734202,4952747⟩,
  ⟨4733838,4952397⟩,
  ⟨4733474,4952048⟩,
  ⟨4733111,4951699⟩,
  ⟨4732748,4951351⟩,
  ⟨4732385,4951003⟩,
  ⟨4732022,4950655⟩
]

theorem screenB558500Block01088_01120 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01088 screenB558500Boundary01120 screenB558500Rows01088_01120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 1088 screenB558500Rows01088_01120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows01120_01152 : List CellEndpoint := [
  ⟨4731660,4950307⟩,
  ⟨4731298,4949960⟩,
  ⟨4730937,4949613⟩,
  ⟨4730575,4949266⟩,
  ⟨4730214,4948919⟩,
  ⟨4729853,4948573⟩,
  ⟨4729493,4948227⟩,
  ⟨4729133,4947881⟩,
  ⟨4728773,4947536⟩,
  ⟨4728413,4947191⟩,
  ⟨4728054,4946846⟩,
  ⟨4727695,4946502⟩,
  ⟨4727336,4946157⟩,
  ⟨4726978,4945813⟩,
  ⟨4726620,4945470⟩,
  ⟨4726262,4945126⟩,
  ⟨4725905,4944783⟩,
  ⟨4725547,4944440⟩,
  ⟨4725190,4944098⟩,
  ⟨4724834,4943756⟩,
  ⟨4724477,4943414⟩,
  ⟨4724121,4943072⟩,
  ⟨4723765,4942730⟩,
  ⟨4723410,4942389⟩,
  ⟨4723055,4942048⟩,
  ⟨4722700,4941708⟩,
  ⟨4722345,4941367⟩,
  ⟨4721991,4941027⟩,
  ⟨4721636,4940687⟩,
  ⟨4721283,4940348⟩,
  ⟨4720929,4940009⟩,
  ⟨4720576,4939670⟩
]

theorem screenB558500Block01120_01152 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01120 screenB558500Boundary01152 screenB558500Rows01120_01152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 1120 screenB558500Rows01120_01152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows01152_01184 : List CellEndpoint := [
  ⟨4720223,4939331⟩,
  ⟨4719870,4938993⟩,
  ⟨4719518,4938654⟩,
  ⟨4719166,4938317⟩,
  ⟨4718814,4937979⟩,
  ⟨4718462,4937642⟩,
  ⟨4718111,4937305⟩,
  ⟨4717760,4936968⟩,
  ⟨4717409,4936631⟩,
  ⟨4717059,4936295⟩,
  ⟨4716709,4935959⟩,
  ⟨4716359,4935623⟩,
  ⟨4716009,4935288⟩,
  ⟨4715660,4934952⟩,
  ⟨4715311,4934618⟩,
  ⟨4714962,4934283⟩,
  ⟨4714613,4933948⟩,
  ⟨4714265,4933614⟩,
  ⟨4713917,4933280⟩,
  ⟨4713570,4932947⟩,
  ⟨4713222,4932614⟩,
  ⟨4712875,4932280⟩,
  ⟨4712528,4931948⟩,
  ⟨4712181,4931615⟩,
  ⟨4711835,4931283⟩,
  ⟨4711489,4930951⟩,
  ⟨4711143,4930619⟩,
  ⟨4710798,4930288⟩,
  ⟨4710452,4929956⟩,
  ⟨4710108,4929625⟩,
  ⟨4709763,4929295⟩,
  ⟨4709418,4928964⟩
]

theorem screenB558500Block01152_01184 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01152 screenB558500Boundary01184 screenB558500Rows01152_01184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 1152 screenB558500Rows01152_01184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows01184_01216 : List CellEndpoint := [
  ⟨4709074,4928634⟩,
  ⟨4708730,4928304⟩,
  ⟨4708387,4927974⟩,
  ⟨4708043,4927645⟩,
  ⟨4707700,4927316⟩,
  ⟨4707357,4926987⟩,
  ⟨4707015,4926658⟩,
  ⟨4706672,4926330⟩,
  ⟨4706330,4926001⟩,
  ⟨4705988,4925674⟩,
  ⟨4705647,4925346⟩,
  ⟨4705306,4925018⟩,
  ⟨4704965,4924691⟩,
  ⟨4704624,4924364⟩,
  ⟨4704283,4924038⟩,
  ⟨4703943,4923711⟩,
  ⟨4703603,4923385⟩,
  ⟨4703264,4923059⟩,
  ⟨4702924,4922734⟩,
  ⟨4702585,4922408⟩,
  ⟨4702246,4922083⟩,
  ⟨4701907,4921758⟩,
  ⟨4701569,4921434⟩,
  ⟨4701231,4921109⟩,
  ⟨4700893,4920785⟩,
  ⟨4700555,4920461⟩,
  ⟨4700218,4920138⟩,
  ⟨4699881,4919814⟩,
  ⟨4699544,4919491⟩,
  ⟨4699207,4919168⟩,
  ⟨4698871,4918846⟩,
  ⟨4698535,4918523⟩
]

theorem screenB558500Block01184_01216 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01184 screenB558500Boundary01216 screenB558500Rows01184_01216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 1184 screenB558500Rows01184_01216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows01216_01248 : List CellEndpoint := [
  ⟨4698199,4918201⟩,
  ⟨4697863,4917879⟩,
  ⟨4697528,4917558⟩,
  ⟨4697193,4917236⟩,
  ⟨4696858,4916915⟩,
  ⟨4696524,4916594⟩,
  ⟨4696189,4916273⟩,
  ⟨4695855,4915953⟩,
  ⟨4695521,4915633⟩,
  ⟨4695188,4915313⟩,
  ⟨4694854,4914993⟩,
  ⟨4694521,4914674⟩,
  ⟨4694188,4914354⟩,
  ⟨4693856,4914035⟩,
  ⟨4693524,4913717⟩,
  ⟨4693191,4913398⟩,
  ⟨4692860,4913080⟩,
  ⟨4692528,4912762⟩,
  ⟨4692197,4912444⟩,
  ⟨4691866,4912126⟩,
  ⟨4691535,4911809⟩,
  ⟨4691204,4911492⟩,
  ⟨4690874,4911175⟩,
  ⟨4690544,4910859⟩,
  ⟨4690214,4910542⟩,
  ⟨4689884,4910226⟩,
  ⟨4689555,4909910⟩,
  ⟨4689226,4909595⟩,
  ⟨4688897,4909279⟩,
  ⟨4688568,4908964⟩,
  ⟨4688240,4908649⟩,
  ⟨4687912,4908334⟩
]

theorem screenB558500Block01216_01248 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01216 screenB558500Boundary01248 screenB558500Rows01216_01248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 1216 screenB558500Rows01216_01248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows01248_01280 : List CellEndpoint := [
  ⟨4687584,4908020⟩,
  ⟨4687256,4907705⟩,
  ⟨4686928,4907391⟩,
  ⟨4686601,4907078⟩,
  ⟨4686274,4906764⟩,
  ⟨4685948,4906451⟩,
  ⟨4685621,4906138⟩,
  ⟨4685295,4905825⟩,
  ⟨4684969,4905512⟩,
  ⟨4684643,4905200⟩,
  ⟨4684318,4904888⟩,
  ⟨4683992,4904576⟩,
  ⟨4683667,4904264⟩,
  ⟨4683342,4903952⟩,
  ⟨4683018,4903641⟩,
  ⟨4682693,4903330⟩,
  ⟨4682369,4903019⟩,
  ⟨4682045,4902709⟩,
  ⟨4681722,4902398⟩,
  ⟨4681398,4902088⟩,
  ⟨4681075,4901778⟩,
  ⟨4680752,4901469⟩,
  ⟨4680430,4901159⟩,
  ⟨4680107,4900850⟩,
  ⟨4679785,4900541⟩,
  ⟨4679463,4900232⟩,
  ⟨4679141,4899924⟩,
  ⟨4678820,4899615⟩,
  ⟨4678498,4899307⟩,
  ⟨4678177,4898999⟩,
  ⟨4677856,4898692⟩,
  ⟨4677536,4898384⟩
]

theorem screenB558500Block01248_01280 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01248 screenB558500Boundary01280 screenB558500Rows01248_01280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 1248 screenB558500Rows01248_01280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows01280_01312 : List CellEndpoint := [
  ⟨4677215,4898077⟩,
  ⟨4676895,4897770⟩,
  ⟨4676575,4897463⟩,
  ⟨4676256,4897157⟩,
  ⟨4675936,4896850⟩,
  ⟨4675617,4896544⟩,
  ⟨4675298,4896238⟩,
  ⟨4674979,4895933⟩,
  ⟨4674661,4895627⟩,
  ⟨4674342,4895322⟩,
  ⟨4674024,4895017⟩,
  ⟨4673706,4894712⟩,
  ⟨4673389,4894408⟩,
  ⟨4673071,4894103⟩,
  ⟨4672754,4893799⟩,
  ⟨4672437,4893495⟩,
  ⟨4672120,4893192⟩,
  ⟨4671804,4892888⟩,
  ⟨4671487,4892585⟩,
  ⟨4671171,4892282⟩,
  ⟨4670855,4891979⟩,
  ⟨4670540,4891676⟩,
  ⟨4670224,4891374⟩,
  ⟨4669909,4891072⟩,
  ⟨4669594,4890770⟩,
  ⟨4669279,4890468⟩,
  ⟨4668965,4890167⟩,
  ⟨4668651,4889865⟩,
  ⟨4668337,4889564⟩,
  ⟨4668023,4889263⟩,
  ⟨4667709,4888963⟩,
  ⟨4667396,4888662⟩
]

theorem screenB558500Block01280_01312 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01280 screenB558500Boundary01312 screenB558500Rows01280_01312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 1280 screenB558500Rows01280_01312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows01312_01344 : List CellEndpoint := [
  ⟨4667082,4888362⟩,
  ⟨4666769,4888062⟩,
  ⟨4666457,4887762⟩,
  ⟨4666144,4887462⟩,
  ⟨4665832,4887163⟩,
  ⟨4665520,4886864⟩,
  ⟨4665208,4886565⟩,
  ⟨4664896,4886266⟩,
  ⟨4664585,4885967⟩,
  ⟨4664273,4885669⟩,
  ⟨4663962,4885371⟩,
  ⟨4663652,4885073⟩,
  ⟨4663341,4884775⟩,
  ⟨4663031,4884478⟩,
  ⟨4662720,4884180⟩,
  ⟨4662411,4883883⟩,
  ⟨4662101,4883586⟩,
  ⟨4661791,4883289⟩,
  ⟨4661482,4882993⟩,
  ⟨4661173,4882697⟩,
  ⟨4660864,4882401⟩,
  ⟨4660555,4882105⟩,
  ⟨4660247,4881809⟩,
  ⟨4659939,4881514⟩,
  ⟨4659631,4881218⟩,
  ⟨4659323,4880923⟩,
  ⟨4659015,4880628⟩,
  ⟨4658708,4880334⟩,
  ⟨4658401,4880039⟩,
  ⟨4658094,4879745⟩,
  ⟨4657787,4879451⟩,
  ⟨4657480,4879157⟩
]

theorem screenB558500Block01312_01344 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01312 screenB558500Boundary01344 screenB558500Rows01312_01344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 1312 screenB558500Rows01312_01344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows01344_01376 : List CellEndpoint := [
  ⟨4657174,4878863⟩,
  ⟨4656868,4878570⟩,
  ⟨4656562,4878277⟩,
  ⟨4656256,4877984⟩,
  ⟨4655951,4877691⟩,
  ⟨4655645,4877398⟩,
  ⟨4655340,4877106⟩,
  ⟨4655035,4876814⟩,
  ⟨4654731,4876521⟩,
  ⟨4654426,4876230⟩,
  ⟨4654122,4875938⟩,
  ⟨4653818,4875647⟩,
  ⟨4653514,4875355⟩,
  ⟨4653210,4875064⟩,
  ⟨4652907,4874773⟩,
  ⟨4652604,4874483⟩,
  ⟨4652301,4874192⟩,
  ⟨4651998,4873902⟩,
  ⟨4651695,4873612⟩,
  ⟨4651393,4873322⟩,
  ⟨4651090,4873033⟩,
  ⟨4650788,4872743⟩,
  ⟨4650487,4872454⟩,
  ⟨4650185,4872165⟩,
  ⟨4649884,4871876⟩,
  ⟨4649582,4871587⟩,
  ⟨4649281,4871299⟩,
  ⟨4648981,4871010⟩,
  ⟨4648680,4870722⟩,
  ⟨4648380,4870434⟩,
  ⟨4648079,4870147⟩,
  ⟨4647779,4869859⟩
]

theorem screenB558500Block01344_01376 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01344 screenB558500Boundary01376 screenB558500Rows01344_01376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 1344 screenB558500Rows01344_01376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows01376_01408 : List CellEndpoint := [
  ⟨4647480,4869572⟩,
  ⟨4647180,4869285⟩,
  ⟨4646881,4868998⟩,
  ⟨4646581,4868711⟩,
  ⟨4646282,4868424⟩,
  ⟨4645983,4868138⟩,
  ⟨4645685,4867852⟩,
  ⟨4645386,4867566⟩,
  ⟨4645088,4867280⟩,
  ⟨4644790,4866995⟩,
  ⟨4644492,4866709⟩,
  ⟨4644195,4866424⟩,
  ⟨4643897,4866139⟩,
  ⟨4643600,4865854⟩,
  ⟨4643303,4865569⟩,
  ⟨4643006,4865285⟩,
  ⟨4642710,4865001⟩,
  ⟨4642413,4864717⟩,
  ⟨4642117,4864433⟩,
  ⟨4641821,4864149⟩,
  ⟨4641525,4863866⟩,
  ⟨4641229,4863582⟩,
  ⟨4640934,4863299⟩,
  ⟨4640639,4863016⟩,
  ⟨4640344,4862733⟩,
  ⟨4640049,4862451⟩,
  ⟨4639754,4862168⟩,
  ⟨4639459,4861886⟩,
  ⟨4639165,4861604⟩,
  ⟨4638871,4861322⟩,
  ⟨4638577,4861041⟩,
  ⟨4638283,4860759⟩
]

theorem screenB558500Block01376_01408 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01376 screenB558500Boundary01408 screenB558500Rows01376_01408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 1376 screenB558500Rows01376_01408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows01408_01440 : List CellEndpoint := [
  ⟨4637990,4860478⟩,
  ⟨4637696,4860197⟩,
  ⟨4637403,4859916⟩,
  ⟨4637110,4859635⟩,
  ⟨4636818,4859355⟩,
  ⟨4636525,4859074⟩,
  ⟨4636233,4858794⟩,
  ⟨4635940,4858514⟩,
  ⟨4635648,4858234⟩,
  ⟨4635356,4857955⟩,
  ⟨4635065,4857675⟩,
  ⟨4634773,4857396⟩,
  ⟨4634482,4857117⟩,
  ⟨4634191,4856838⟩,
  ⟨4633900,4856559⟩,
  ⟨4633609,4856281⟩,
  ⟨4633319,4856002⟩,
  ⟨4633029,4855724⟩,
  ⟨4632738,4855446⟩,
  ⟨4632448,4855168⟩,
  ⟨4632159,4854891⟩,
  ⟨4631869,4854613⟩,
  ⟨4631580,4854336⟩,
  ⟨4631290,4854059⟩,
  ⟨4631001,4853782⟩,
  ⟨4630713,4853505⟩,
  ⟨4630424,4853229⟩,
  ⟨4630135,4852952⟩,
  ⟨4629847,4852676⟩,
  ⟨4629559,4852400⟩,
  ⟨4629271,4852124⟩,
  ⟨4628983,4851849⟩
]

theorem screenB558500Block01408_01440 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01408 screenB558500Boundary01440 screenB558500Rows01408_01440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 1408 screenB558500Rows01408_01440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows01440_01472 : List CellEndpoint := [
  ⟨4628696,4851573⟩,
  ⟨4628408,4851298⟩,
  ⟨4628121,4851023⟩,
  ⟨4627834,4850748⟩,
  ⟨4627547,4850473⟩,
  ⟨4627261,4850198⟩,
  ⟨4626974,4849924⟩,
  ⟨4626688,4849650⟩,
  ⟨4626402,4849376⟩,
  ⟨4626116,4849102⟩,
  ⟨4625830,4848828⟩,
  ⟨4625545,4848554⟩,
  ⟨4625259,4848281⟩,
  ⟨4624974,4848008⟩,
  ⟨4624689,4847735⟩,
  ⟨4624404,4847462⟩,
  ⟨4624120,4847189⟩,
  ⟨4623835,4846917⟩,
  ⟨4623551,4846644⟩,
  ⟨4623267,4846372⟩,
  ⟨4622983,4846100⟩,
  ⟨4622699,4845828⟩,
  ⟨4622415,4845557⟩,
  ⟨4622132,4845285⟩,
  ⟨4621849,4845014⟩,
  ⟨4621566,4844743⟩,
  ⟨4621283,4844472⟩,
  ⟨4621000,4844201⟩,
  ⟨4620718,4843930⟩,
  ⟨4620435,4843660⟩,
  ⟨4620153,4843389⟩,
  ⟨4619871,4843119⟩
]

theorem screenB558500Block01440_01472 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01440 screenB558500Boundary01472 screenB558500Rows01440_01472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 1440 screenB558500Rows01440_01472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows01472_01504 : List CellEndpoint := [
  ⟨4619589,4842849⟩,
  ⟨4619308,4842580⟩,
  ⟨4619026,4842310⟩,
  ⟨4618745,4842040⟩,
  ⟨4618464,4841771⟩,
  ⟨4618183,4841502⟩,
  ⟨4617902,4841233⟩,
  ⟨4617621,4840964⟩,
  ⟨4617341,4840696⟩,
  ⟨4617061,4840427⟩,
  ⟨4616781,4840159⟩,
  ⟨4616501,4839891⟩,
  ⟨4616221,4839623⟩,
  ⟨4615941,4839355⟩,
  ⟨4615662,4839088⟩,
  ⟨4615383,4838820⟩,
  ⟨4615104,4838553⟩,
  ⟨4614825,4838286⟩,
  ⟨4614546,4838019⟩,
  ⟨4614268,4837752⟩,
  ⟨4613989,4837486⟩,
  ⟨4613711,4837219⟩,
  ⟨4613433,4836953⟩,
  ⟨4613155,4836687⟩,
  ⟨4612878,4836421⟩,
  ⟨4612600,4836155⟩,
  ⟨4612323,4835889⟩,
  ⟨4612046,4835624⟩,
  ⟨4611769,4835359⟩,
  ⟨4611492,4835093⟩,
  ⟨4611215,4834828⟩,
  ⟨4610939,4834564⟩
]

theorem screenB558500Block01472_01504 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01472 screenB558500Boundary01504 screenB558500Rows01472_01504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 1472 screenB558500Rows01472_01504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows01504_01536 : List CellEndpoint := [
  ⟨4610662,4834299⟩,
  ⟨4610386,4834035⟩,
  ⟨4610110,4833770⟩,
  ⟨4609834,4833506⟩,
  ⟨4609559,4833242⟩,
  ⟨4609283,4832978⟩,
  ⟨4609008,4832715⟩,
  ⟨4608733,4832451⟩,
  ⟨4608458,4832188⟩,
  ⟨4608183,4831925⟩,
  ⟨4607908,4831661⟩,
  ⟨4607634,4831399⟩,
  ⟨4607360,4831136⟩,
  ⟨4607085,4830873⟩,
  ⟨4606812,4830611⟩,
  ⟨4606538,4830349⟩,
  ⟨4606264,4830087⟩,
  ⟨4605991,4829825⟩,
  ⟨4605717,4829563⟩,
  ⟨4605444,4829301⟩,
  ⟨4605171,4829040⟩,
  ⟨4604898,4828779⟩,
  ⟨4604626,4828518⟩,
  ⟨4604353,4828257⟩,
  ⟨4604081,4827996⟩,
  ⟨4603809,4827735⟩,
  ⟨4603537,4827475⟩,
  ⟨4603265,4827214⟩,
  ⟨4602993,4826954⟩,
  ⟨4602721,4826694⟩,
  ⟨4602450,4826434⟩,
  ⟨4602179,4826175⟩
]

theorem screenB558500Block01504_01536 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01504 screenB558500Boundary01536 screenB558500Rows01504_01536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 1504 screenB558500Rows01504_01536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows01536_01568 : List CellEndpoint := [
  ⟨4601908,4825915⟩,
  ⟨4601637,4825656⟩,
  ⟨4601366,4825396⟩,
  ⟨4601096,4825137⟩,
  ⟨4600825,4824878⟩,
  ⟨4600555,4824620⟩,
  ⟨4600285,4824361⟩,
  ⟨4600015,4824103⟩,
  ⟨4599745,4823844⟩,
  ⟨4599476,4823586⟩,
  ⟨4599206,4823328⟩,
  ⟨4598937,4823070⟩,
  ⟨4598668,4822813⟩,
  ⟨4598399,4822555⟩,
  ⟨4598130,4822298⟩,
  ⟨4597862,4822041⟩,
  ⟨4597593,4821783⟩,
  ⟨4597325,4821527⟩,
  ⟨4597057,4821270⟩,
  ⟨4596789,4821013⟩,
  ⟨4596521,4820757⟩,
  ⟨4596253,4820500⟩,
  ⟨4595986,4820244⟩,
  ⟨4595718,4819988⟩,
  ⟨4595451,4819732⟩,
  ⟨4595184,4819477⟩,
  ⟨4594917,4819221⟩,
  ⟨4594650,4818966⟩,
  ⟨4594384,4818710⟩,
  ⟨4594117,4818455⟩,
  ⟨4593851,4818200⟩,
  ⟨4593585,4817946⟩
]

theorem screenB558500Block01536_01568 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01536 screenB558500Boundary01568 screenB558500Rows01536_01568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 1536 screenB558500Rows01536_01568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows01568_01600 : List CellEndpoint := [
  ⟨4593319,4817691⟩,
  ⟨4593053,4817436⟩,
  ⟨4592787,4817182⟩,
  ⟨4592522,4816928⟩,
  ⟨4592257,4816674⟩,
  ⟨4591991,4816420⟩,
  ⟨4591726,4816166⟩,
  ⟨4591461,4815913⟩,
  ⟨4591197,4815659⟩,
  ⟨4590932,4815406⟩,
  ⟨4590668,4815153⟩,
  ⟨4590403,4814900⟩,
  ⟨4590139,4814647⟩,
  ⟨4589875,4814394⟩,
  ⟨4589612,4814141⟩,
  ⟨4589348,4813889⟩,
  ⟨4589084,4813637⟩,
  ⟨4588821,4813385⟩,
  ⟨4588558,4813133⟩,
  ⟨4588295,4812881⟩,
  ⟨4588032,4812629⟩,
  ⟨4587769,4812378⟩,
  ⟨4587506,4812126⟩,
  ⟨4587244,4811875⟩,
  ⟨4586982,4811624⟩,
  ⟨4586720,4811373⟩,
  ⟨4586458,4811122⟩,
  ⟨4586196,4810871⟩,
  ⟨4585934,4810621⟩,
  ⟨4585673,4810370⟩,
  ⟨4585411,4810120⟩,
  ⟨4585150,4809870⟩
]

theorem screenB558500Block01568_01600 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01568 screenB558500Boundary01600 screenB558500Rows01568_01600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 1568 screenB558500Rows01568_01600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows01600_01632 : List CellEndpoint := [
  ⟨4584889,4809620⟩,
  ⟨4584628,4809370⟩,
  ⟨4584367,4809121⟩,
  ⟨4584106,4808871⟩,
  ⟨4583846,4808622⟩,
  ⟨4583586,4808373⟩,
  ⟨4583325,4808124⟩,
  ⟨4583065,4807875⟩,
  ⟨4582805,4807626⟩,
  ⟨4582546,4807377⟩,
  ⟨4582286,4807129⟩,
  ⟨4582027,4806880⟩,
  ⟨4581767,4806632⟩,
  ⟨4581508,4806384⟩,
  ⟨4581249,4806136⟩,
  ⟨4580990,4805888⟩,
  ⟨4580732,4805641⟩,
  ⟨4580473,4805393⟩,
  ⟨4580215,4805146⟩,
  ⟨4579956,4804898⟩,
  ⟨4579698,4804651⟩,
  ⟨4579440,4804404⟩,
  ⟨4579182,4804158⟩,
  ⟨4578925,4803911⟩,
  ⟨4578667,4803664⟩,
  ⟨4578410,4803418⟩,
  ⟨4578152,4803172⟩,
  ⟨4577895,4802926⟩,
  ⟨4577638,4802680⟩,
  ⟨4577381,4802434⟩,
  ⟨4577125,4802188⟩,
  ⟨4576868,4801943⟩
]

theorem screenB558500Block01600_01632 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01600 screenB558500Boundary01632 screenB558500Rows01600_01632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 1600 screenB558500Rows01600_01632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows01632_01664 : List CellEndpoint := [
  ⟨4576612,4801697⟩,
  ⟨4576356,4801452⟩,
  ⟨4576099,4801207⟩,
  ⟨4575843,4800962⟩,
  ⟨4575588,4800717⟩,
  ⟨4575332,4800472⟩,
  ⟨4575076,4800228⟩,
  ⟨4574821,4799983⟩,
  ⟨4574566,4799739⟩,
  ⟨4574311,4799495⟩,
  ⟨4574056,4799251⟩,
  ⟨4573801,4799007⟩,
  ⟨4573546,4798763⟩,
  ⟨4573292,4798519⟩,
  ⟨4573037,4798276⟩,
  ⟨4572783,4798032⟩,
  ⟨4572529,4797789⟩,
  ⟨4572275,4797546⟩,
  ⟨4572021,4797303⟩,
  ⟨4571767,4797060⟩,
  ⟨4571514,4796818⟩,
  ⟨4571260,4796575⟩,
  ⟨4571007,4796333⟩,
  ⟨4570754,4796091⟩,
  ⟨4570501,4795848⟩,
  ⟨4570248,4795606⟩,
  ⟨4569995,4795365⟩,
  ⟨4569743,4795123⟩,
  ⟨4569490,4794881⟩,
  ⟨4569238,4794640⟩,
  ⟨4568986,4794398⟩,
  ⟨4568734,4794157⟩
]

theorem screenB558500Block01632_01664 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01632 screenB558500Boundary01664 screenB558500Rows01632_01664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 1632 screenB558500Rows01632_01664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows01664_01696 : List CellEndpoint := [
  ⟨4568482,4793916⟩,
  ⟨4568230,4793675⟩,
  ⟨4567979,4793434⟩,
  ⟨4567727,4793194⟩,
  ⟨4567476,4792953⟩,
  ⟨4567225,4792713⟩,
  ⟨4566974,4792473⟩,
  ⟨4566723,4792232⟩,
  ⟨4566472,4791992⟩,
  ⟨4566221,4791753⟩,
  ⟨4565971,4791513⟩,
  ⟨4565720,4791273⟩,
  ⟨4565470,4791034⟩,
  ⟨4565220,4790794⟩,
  ⟨4564970,4790555⟩,
  ⟨4564720,4790316⟩,
  ⟨4564470,4790077⟩,
  ⟨4564221,4789838⟩,
  ⟨4563972,4789600⟩,
  ⟨4563722,4789361⟩,
  ⟨4563473,4789123⟩,
  ⟨4563224,4788885⟩,
  ⟨4562975,4788646⟩,
  ⟨4562726,4788408⟩,
  ⟨4562478,4788170⟩,
  ⟨4562229,4787933⟩,
  ⟨4561981,4787695⟩,
  ⟨4561733,4787458⟩,
  ⟨4561485,4787220⟩,
  ⟨4561237,4786983⟩,
  ⟨4560989,4786746⟩,
  ⟨4560741,4786509⟩
]

theorem screenB558500Block01664_01696 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01664 screenB558500Boundary01696 screenB558500Rows01664_01696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 1664 screenB558500Rows01664_01696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows01696_01728 : List CellEndpoint := [
  ⟨4560494,4786272⟩,
  ⟨4560246,4786035⟩,
  ⟨4559999,4785799⟩,
  ⟨4559752,4785562⟩,
  ⟨4559505,4785326⟩,
  ⟨4559258,4785090⟩,
  ⟨4559011,4784854⟩,
  ⟨4558765,4784618⟩,
  ⟨4558518,4784382⟩,
  ⟨4558272,4784146⟩,
  ⟨4558026,4783910⟩,
  ⟨4557780,4783675⟩,
  ⟨4557534,4783440⟩,
  ⟨4557288,4783204⟩,
  ⟨4557042,4782969⟩,
  ⟨4556797,4782734⟩,
  ⟨4556551,4782500⟩,
  ⟨4556306,4782265⟩,
  ⟨4556061,4782030⟩,
  ⟨4555816,4781796⟩,
  ⟨4555571,4781562⟩,
  ⟨4555326,4781327⟩,
  ⟨4555082,4781093⟩,
  ⟨4554837,4780859⟩,
  ⟨4554593,4780626⟩,
  ⟨4554349,4780392⟩,
  ⟨4554104,4780158⟩,
  ⟨4553860,4779925⟩,
  ⟨4553617,4779692⟩,
  ⟨4553373,4779458⟩,
  ⟨4553129,4779225⟩,
  ⟨4552886,4778992⟩
]

theorem screenB558500Block01696_01728 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01696 screenB558500Boundary01728 screenB558500Rows01696_01728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 1696 screenB558500Rows01696_01728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows01728_01760 : List CellEndpoint := [
  ⟨4552643,4778760⟩,
  ⟨4552399,4778527⟩,
  ⟨4552156,4778294⟩,
  ⟨4551913,4778062⟩,
  ⟨4551670,4777830⟩,
  ⟨4551428,4777597⟩,
  ⟨4551185,4777365⟩,
  ⟨4550943,4777133⟩,
  ⟨4550700,4776902⟩,
  ⟨4550458,4776670⟩,
  ⟨4550216,4776438⟩,
  ⟨4549974,4776207⟩,
  ⟨4549732,4775976⟩,
  ⟨4549491,4775744⟩,
  ⟨4549249,4775513⟩,
  ⟨4549008,4775282⟩,
  ⟨4548767,4775051⟩,
  ⟨4548525,4774821⟩,
  ⟨4548284,4774590⟩,
  ⟨4548043,4774360⟩,
  ⟨4547803,4774129⟩,
  ⟨4547562,4773899⟩,
  ⟨4547321,4773669⟩,
  ⟨4547081,4773439⟩,
  ⟨4546841,4773209⟩,
  ⟨4546601,4772979⟩,
  ⟨4546361,4772750⟩,
  ⟨4546121,4772520⟩,
  ⟨4545881,4772291⟩,
  ⟨4545641,4772062⟩,
  ⟨4545402,4771832⟩,
  ⟨4545162,4771603⟩
]

theorem screenB558500Block01728_01760 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01728 screenB558500Boundary01760 screenB558500Rows01728_01760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 1728 screenB558500Rows01728_01760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows01760_01792 : List CellEndpoint := [
  ⟨4544923,4771375⟩,
  ⟨4544684,4771146⟩,
  ⟨4544445,4770917⟩,
  ⟨4544206,4770689⟩,
  ⟨4543967,4770460⟩,
  ⟨4543728,4770232⟩,
  ⟨4543490,4770004⟩,
  ⟨4543251,4769776⟩,
  ⟨4543013,4769548⟩,
  ⟨4542775,4769320⟩,
  ⟨4542537,4769092⟩,
  ⟨4542299,4768864⟩,
  ⟨4542061,4768637⟩,
  ⟨4541824,4768410⟩,
  ⟨4541586,4768182⟩,
  ⟨4541349,4767955⟩,
  ⟨4541111,4767728⟩,
  ⟨4540874,4767501⟩,
  ⟨4540637,4767275⟩,
  ⟨4540400,4767048⟩,
  ⟨4540163,4766821⟩,
  ⟨4539926,4766595⟩,
  ⟨4539690,4766369⟩,
  ⟨4539453,4766143⟩,
  ⟨4539217,4765916⟩,
  ⟨4538981,4765690⟩,
  ⟨4538745,4765465⟩,
  ⟨4538509,4765239⟩,
  ⟨4538273,4765013⟩,
  ⟨4538037,4764788⟩,
  ⟨4537802,4764562⟩,
  ⟨4537566,4764337⟩
]

theorem screenB558500Block01760_01792 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01760 screenB558500Boundary01792 screenB558500Rows01760_01792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 1760 screenB558500Rows01760_01792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows01792_01824 : List CellEndpoint := [
  ⟨4537331,4764112⟩,
  ⟨4537095,4763887⟩,
  ⟨4536860,4763662⟩,
  ⟨4536625,4763437⟩,
  ⟨4536390,4763213⟩,
  ⟨4536156,4762988⟩,
  ⟨4535921,4762764⟩,
  ⟨4535686,4762539⟩,
  ⟨4535452,4762315⟩,
  ⟨4535218,4762091⟩,
  ⟨4534984,4761867⟩,
  ⟨4534749,4761643⟩,
  ⟨4534516,4761420⟩,
  ⟨4534282,4761196⟩,
  ⟨4534048,4760972⟩,
  ⟨4533814,4760749⟩,
  ⟨4533581,4760526⟩,
  ⟨4533348,4760302⟩,
  ⟨4533114,4760079⟩,
  ⟨4532881,4759856⟩,
  ⟨4532648,4759634⟩,
  ⟨4532415,4759411⟩,
  ⟨4532183,4759188⟩,
  ⟨4531950,4758966⟩,
  ⟨4531717,4758743⟩,
  ⟨4531485,4758521⟩,
  ⟨4531253,4758299⟩,
  ⟨4531020,4758077⟩,
  ⟨4530788,4757855⟩,
  ⟨4530556,4757633⟩,
  ⟨4530325,4757411⟩,
  ⟨4530093,4757190⟩
]

theorem screenB558500Block01792_01824 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01792 screenB558500Boundary01824 screenB558500Rows01792_01824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 1792 screenB558500Rows01792_01824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows01824_01856 : List CellEndpoint := [
  ⟨4529861,4756968⟩,
  ⟨4529630,4756747⟩,
  ⟨4529398,4756526⟩,
  ⟨4529167,4756304⟩,
  ⟨4528936,4756083⟩,
  ⟨4528705,4755862⟩,
  ⟨4528474,4755642⟩,
  ⟨4528243,4755421⟩,
  ⟨4528013,4755200⟩,
  ⟨4527782,4754980⟩,
  ⟨4527552,4754759⟩,
  ⟨4527321,4754539⟩,
  ⟨4527091,4754319⟩,
  ⟨4526861,4754099⟩,
  ⟨4526631,4753879⟩,
  ⟨4526401,4753659⟩,
  ⟨4526171,4753440⟩,
  ⟨4525942,4753220⟩,
  ⟨4525712,4753000⟩,
  ⟨4525483,4752781⟩,
  ⟨4525254,4752562⟩,
  ⟨4525024,4752343⟩,
  ⟨4524795,4752124⟩,
  ⟨4524566,4751905⟩,
  ⟨4524337,4751686⟩,
  ⟨4524109,4751467⟩,
  ⟨4523880,4751248⟩,
  ⟨4523652,4751030⟩,
  ⟨4523423,4750812⟩,
  ⟨4523195,4750593⟩,
  ⟨4522967,4750375⟩,
  ⟨4522739,4750157⟩
]

theorem screenB558500Block01824_01856 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01824 screenB558500Boundary01856 screenB558500Rows01824_01856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 1824 screenB558500Rows01824_01856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows01856_01888 : List CellEndpoint := [
  ⟨4522511,4749939⟩,
  ⟨4522283,4749721⟩,
  ⟨4522055,4749503⟩,
  ⟨4521828,4749286⟩,
  ⟨4521600,4749068⟩,
  ⟨4521373,4748851⟩,
  ⟨4521145,4748633⟩,
  ⟨4520918,4748416⟩,
  ⟨4520691,4748199⟩,
  ⟨4520464,4747982⟩,
  ⟨4520237,4747765⟩,
  ⟨4520011,4747548⟩,
  ⟨4519784,4747332⟩,
  ⟨4519558,4747115⟩,
  ⟨4519331,4746899⟩,
  ⟨4519105,4746682⟩,
  ⟨4518879,4746466⟩,
  ⟨4518653,4746250⟩,
  ⟨4518427,4746034⟩,
  ⟨4518201,4745818⟩,
  ⟨4517975,4745602⟩,
  ⟨4517750,4745386⟩,
  ⟨4517524,4745171⟩,
  ⟨4517299,4744955⟩,
  ⟨4517073,4744740⟩,
  ⟨4516848,4744525⟩,
  ⟨4516623,4744309⟩,
  ⟨4516398,4744094⟩,
  ⟨4516173,4743879⟩,
  ⟨4515949,4743664⟩,
  ⟨4515724,4743450⟩,
  ⟨4515499,4743235⟩
]

theorem screenB558500Block01856_01888 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01856 screenB558500Boundary01888 screenB558500Rows01856_01888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 1856 screenB558500Rows01856_01888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows01888_01920 : List CellEndpoint := [
  ⟨4515275,4743020⟩,
  ⟨4515051,4742806⟩,
  ⟨4514827,4742592⟩,
  ⟨4514602,4742377⟩,
  ⟨4514378,4742163⟩,
  ⟨4514155,4741949⟩,
  ⟨4513931,4741735⟩,
  ⟨4513707,4741521⟩,
  ⟨4513484,4741308⟩,
  ⟨4513260,4741094⟩,
  ⟨4513037,4740881⟩,
  ⟨4512814,4740667⟩,
  ⟨4512590,4740454⟩,
  ⟨4512367,4740241⟩,
  ⟨4512145,4740027⟩,
  ⟨4511922,4739814⟩,
  ⟨4511699,4739602⟩,
  ⟨4511476,4739389⟩,
  ⟨4511254,4739176⟩,
  ⟨4511032,4738963⟩,
  ⟨4510809,4738751⟩,
  ⟨4510587,4738539⟩,
  ⟨4510365,4738326⟩,
  ⟨4510143,4738114⟩,
  ⟨4509921,4737902⟩,
  ⟨4509700,4737690⟩,
  ⟨4509478,4737478⟩,
  ⟨4509256,4737266⟩,
  ⟨4509035,4737055⟩,
  ⟨4508814,4736843⟩,
  ⟨4508593,4736632⟩,
  ⟨4508371,4736420⟩
]

theorem screenB558500Block01888_01920 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01888 screenB558500Boundary01920 screenB558500Rows01888_01920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 1888 screenB558500Rows01888_01920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows01920_01952 : List CellEndpoint := [
  ⟨4508150,4736209⟩,
  ⟨4507930,4735998⟩,
  ⟨4507709,4735787⟩,
  ⟨4507488,4735576⟩,
  ⟨4507267,4735365⟩,
  ⟨4507047,4735154⟩,
  ⟨4506827,4734944⟩,
  ⟨4506606,4734733⟩,
  ⟨4506386,4734523⟩,
  ⟨4506166,4734312⟩,
  ⟨4505946,4734102⟩,
  ⟨4505726,4733892⟩,
  ⟨4505507,4733682⟩,
  ⟨4505287,4733472⟩,
  ⟨4505067,4733262⟩,
  ⟨4504848,4733052⟩,
  ⟨4504629,4732842⟩,
  ⟨4504409,4732633⟩,
  ⟨4504190,4732423⟩,
  ⟨4503971,4732214⟩,
  ⟨4503752,4732005⟩,
  ⟨4503534,4731796⟩,
  ⟨4503315,4731587⟩,
  ⟨4503096,4731378⟩,
  ⟨4502878,4731169⟩,
  ⟨4502659,4730960⟩,
  ⟨4502441,4730751⟩,
  ⟨4502223,4730543⟩,
  ⟨4502005,4730334⟩,
  ⟨4501787,4730126⟩,
  ⟨4501569,4729918⟩,
  ⟨4501351,4729709⟩
]

theorem screenB558500Block01920_01952 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01920 screenB558500Boundary01952 screenB558500Rows01920_01952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 1920 screenB558500Rows01920_01952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows01952_01984 : List CellEndpoint := [
  ⟨4501133,4729501⟩,
  ⟨4500916,4729293⟩,
  ⟨4500698,4729086⟩,
  ⟨4500481,4728878⟩,
  ⟨4500264,4728670⟩,
  ⟨4500047,4728463⟩,
  ⟨4499829,4728255⟩,
  ⟨4499612,4728048⟩,
  ⟨4499396,4727840⟩,
  ⟨4499179,4727633⟩,
  ⟨4498962,4727426⟩,
  ⟨4498746,4727219⟩,
  ⟨4498529,4727012⟩,
  ⟨4498313,4726805⟩,
  ⟨4498096,4726599⟩,
  ⟨4497880,4726392⟩,
  ⟨4497664,4726185⟩,
  ⟨4497448,4725979⟩,
  ⟨4497232,4725773⟩,
  ⟨4497017,4725566⟩,
  ⟨4496801,4725360⟩,
  ⟨4496585,4725154⟩,
  ⟨4496370,4724948⟩,
  ⟨4496155,4724743⟩,
  ⟨4495939,4724537⟩,
  ⟨4495724,4724331⟩,
  ⟨4495509,4724126⟩,
  ⟨4495294,4723920⟩,
  ⟨4495079,4723715⟩,
  ⟨4494864,4723509⟩,
  ⟨4494650,4723304⟩,
  ⟨4494435,4723099⟩
]

theorem screenB558500Block01952_01984 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01952 screenB558500Boundary01984 screenB558500Rows01952_01984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 1952 screenB558500Rows01952_01984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows01984_02016 : List CellEndpoint := [
  ⟨4494221,4722894⟩,
  ⟨4494006,4722689⟩,
  ⟨4493792,4722485⟩,
  ⟨4493578,4722280⟩,
  ⟨4493364,4722075⟩,
  ⟨4493150,4721871⟩,
  ⟨4492936,4721666⟩,
  ⟨4492722,4721462⟩,
  ⟨4492508,4721258⟩,
  ⟨4492295,4721054⟩,
  ⟨4492081,4720850⟩,
  ⟨4491868,4720646⟩,
  ⟨4491655,4720442⟩,
  ⟨4491441,4720238⟩,
  ⟨4491228,4720034⟩,
  ⟨4491015,4719831⟩,
  ⟨4490802,4719627⟩,
  ⟨4490589,4719424⟩,
  ⟨4490377,4719221⟩,
  ⟨4490164,4719017⟩,
  ⟨4489952,4718814⟩,
  ⟨4489739,4718611⟩,
  ⟨4489527,4718408⟩,
  ⟨4489315,4718206⟩,
  ⟨4489102,4718003⟩,
  ⟨4488890,4717800⟩,
  ⟨4488679,4717598⟩,
  ⟨4488467,4717395⟩,
  ⟨4488255,4717193⟩,
  ⟨4488043,4716991⟩,
  ⟨4487832,4716788⟩,
  ⟨4487620,4716586⟩
]

theorem screenB558500Block01984_02016 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01984 screenB558500Boundary02016 screenB558500Rows01984_02016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 1984 screenB558500Rows01984_02016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows02016_02048 : List CellEndpoint := [
  ⟨4487409,4716384⟩,
  ⟨4487198,4716183⟩,
  ⟨4486986,4715981⟩,
  ⟨4486775,4715779⟩,
  ⟨4486564,4715577⟩,
  ⟨4486353,4715376⟩,
  ⟨4486143,4715174⟩,
  ⟨4485932,4714973⟩,
  ⟨4485721,4714772⟩,
  ⟨4485511,4714571⟩,
  ⟨4485300,4714370⟩,
  ⟨4485090,4714169⟩,
  ⟨4484880,4713968⟩,
  ⟨4484670,4713767⟩,
  ⟨4484460,4713566⟩,
  ⟨4484250,4713366⟩,
  ⟨4484040,4713165⟩,
  ⟨4483830,4712965⟩,
  ⟨4483620,4712764⟩,
  ⟨4483411,4712564⟩,
  ⟨4483201,4712364⟩,
  ⟨4482992,4712164⟩,
  ⟨4482783,4711964⟩,
  ⟨4482574,4711764⟩,
  ⟨4482364,4711564⟩,
  ⟨4482155,4711364⟩,
  ⟨4481947,4711165⟩,
  ⟨4481738,4710965⟩,
  ⟨4481529,4710766⟩,
  ⟨4481320,4710566⟩,
  ⟨4481112,4710367⟩,
  ⟨4480903,4710168⟩
]

theorem screenB558500Block02016_02048 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02016 screenB558500Boundary02048 screenB558500Rows02016_02048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 2016 screenB558500Rows02016_02048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows01024_01088 : List CellEndpoint := screenB558500Rows01024_01056++screenB558500Rows01056_01088
theorem screenB558500Block01024_01088 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01024 screenB558500Boundary01088 screenB558500Rows01024_01088 :=
  screenB558500Block01024_01056.append screenB558500Block01056_01088

def screenB558500Rows01088_01152 : List CellEndpoint := screenB558500Rows01088_01120++screenB558500Rows01120_01152
theorem screenB558500Block01088_01152 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01088 screenB558500Boundary01152 screenB558500Rows01088_01152 :=
  screenB558500Block01088_01120.append screenB558500Block01120_01152

def screenB558500Rows01024_01152 : List CellEndpoint := screenB558500Rows01024_01088++screenB558500Rows01088_01152
theorem screenB558500Block01024_01152 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01024 screenB558500Boundary01152 screenB558500Rows01024_01152 :=
  screenB558500Block01024_01088.append screenB558500Block01088_01152

def screenB558500Rows01152_01216 : List CellEndpoint := screenB558500Rows01152_01184++screenB558500Rows01184_01216
theorem screenB558500Block01152_01216 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01152 screenB558500Boundary01216 screenB558500Rows01152_01216 :=
  screenB558500Block01152_01184.append screenB558500Block01184_01216

def screenB558500Rows01216_01280 : List CellEndpoint := screenB558500Rows01216_01248++screenB558500Rows01248_01280
theorem screenB558500Block01216_01280 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01216 screenB558500Boundary01280 screenB558500Rows01216_01280 :=
  screenB558500Block01216_01248.append screenB558500Block01248_01280

def screenB558500Rows01152_01280 : List CellEndpoint := screenB558500Rows01152_01216++screenB558500Rows01216_01280
theorem screenB558500Block01152_01280 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01152 screenB558500Boundary01280 screenB558500Rows01152_01280 :=
  screenB558500Block01152_01216.append screenB558500Block01216_01280

def screenB558500Rows01024_01280 : List CellEndpoint := screenB558500Rows01024_01152++screenB558500Rows01152_01280
theorem screenB558500Block01024_01280 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01024 screenB558500Boundary01280 screenB558500Rows01024_01280 :=
  screenB558500Block01024_01152.append screenB558500Block01152_01280

def screenB558500Rows01280_01344 : List CellEndpoint := screenB558500Rows01280_01312++screenB558500Rows01312_01344
theorem screenB558500Block01280_01344 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01280 screenB558500Boundary01344 screenB558500Rows01280_01344 :=
  screenB558500Block01280_01312.append screenB558500Block01312_01344

def screenB558500Rows01344_01408 : List CellEndpoint := screenB558500Rows01344_01376++screenB558500Rows01376_01408
theorem screenB558500Block01344_01408 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01344 screenB558500Boundary01408 screenB558500Rows01344_01408 :=
  screenB558500Block01344_01376.append screenB558500Block01376_01408

def screenB558500Rows01280_01408 : List CellEndpoint := screenB558500Rows01280_01344++screenB558500Rows01344_01408
theorem screenB558500Block01280_01408 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01280 screenB558500Boundary01408 screenB558500Rows01280_01408 :=
  screenB558500Block01280_01344.append screenB558500Block01344_01408

def screenB558500Rows01408_01472 : List CellEndpoint := screenB558500Rows01408_01440++screenB558500Rows01440_01472
theorem screenB558500Block01408_01472 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01408 screenB558500Boundary01472 screenB558500Rows01408_01472 :=
  screenB558500Block01408_01440.append screenB558500Block01440_01472

def screenB558500Rows01472_01536 : List CellEndpoint := screenB558500Rows01472_01504++screenB558500Rows01504_01536
theorem screenB558500Block01472_01536 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01472 screenB558500Boundary01536 screenB558500Rows01472_01536 :=
  screenB558500Block01472_01504.append screenB558500Block01504_01536

def screenB558500Rows01408_01536 : List CellEndpoint := screenB558500Rows01408_01472++screenB558500Rows01472_01536
theorem screenB558500Block01408_01536 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01408 screenB558500Boundary01536 screenB558500Rows01408_01536 :=
  screenB558500Block01408_01472.append screenB558500Block01472_01536

def screenB558500Rows01280_01536 : List CellEndpoint := screenB558500Rows01280_01408++screenB558500Rows01408_01536
theorem screenB558500Block01280_01536 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01280 screenB558500Boundary01536 screenB558500Rows01280_01536 :=
  screenB558500Block01280_01408.append screenB558500Block01408_01536

def screenB558500Rows01024_01536 : List CellEndpoint := screenB558500Rows01024_01280++screenB558500Rows01280_01536
theorem screenB558500Block01024_01536 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01024 screenB558500Boundary01536 screenB558500Rows01024_01536 :=
  screenB558500Block01024_01280.append screenB558500Block01280_01536

def screenB558500Rows01536_01600 : List CellEndpoint := screenB558500Rows01536_01568++screenB558500Rows01568_01600
theorem screenB558500Block01536_01600 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01536 screenB558500Boundary01600 screenB558500Rows01536_01600 :=
  screenB558500Block01536_01568.append screenB558500Block01568_01600

def screenB558500Rows01600_01664 : List CellEndpoint := screenB558500Rows01600_01632++screenB558500Rows01632_01664
theorem screenB558500Block01600_01664 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01600 screenB558500Boundary01664 screenB558500Rows01600_01664 :=
  screenB558500Block01600_01632.append screenB558500Block01632_01664

def screenB558500Rows01536_01664 : List CellEndpoint := screenB558500Rows01536_01600++screenB558500Rows01600_01664
theorem screenB558500Block01536_01664 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01536 screenB558500Boundary01664 screenB558500Rows01536_01664 :=
  screenB558500Block01536_01600.append screenB558500Block01600_01664

def screenB558500Rows01664_01728 : List CellEndpoint := screenB558500Rows01664_01696++screenB558500Rows01696_01728
theorem screenB558500Block01664_01728 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01664 screenB558500Boundary01728 screenB558500Rows01664_01728 :=
  screenB558500Block01664_01696.append screenB558500Block01696_01728

def screenB558500Rows01728_01792 : List CellEndpoint := screenB558500Rows01728_01760++screenB558500Rows01760_01792
theorem screenB558500Block01728_01792 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01728 screenB558500Boundary01792 screenB558500Rows01728_01792 :=
  screenB558500Block01728_01760.append screenB558500Block01760_01792

def screenB558500Rows01664_01792 : List CellEndpoint := screenB558500Rows01664_01728++screenB558500Rows01728_01792
theorem screenB558500Block01664_01792 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01664 screenB558500Boundary01792 screenB558500Rows01664_01792 :=
  screenB558500Block01664_01728.append screenB558500Block01728_01792

def screenB558500Rows01536_01792 : List CellEndpoint := screenB558500Rows01536_01664++screenB558500Rows01664_01792
theorem screenB558500Block01536_01792 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01536 screenB558500Boundary01792 screenB558500Rows01536_01792 :=
  screenB558500Block01536_01664.append screenB558500Block01664_01792

def screenB558500Rows01792_01856 : List CellEndpoint := screenB558500Rows01792_01824++screenB558500Rows01824_01856
theorem screenB558500Block01792_01856 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01792 screenB558500Boundary01856 screenB558500Rows01792_01856 :=
  screenB558500Block01792_01824.append screenB558500Block01824_01856

def screenB558500Rows01856_01920 : List CellEndpoint := screenB558500Rows01856_01888++screenB558500Rows01888_01920
theorem screenB558500Block01856_01920 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01856 screenB558500Boundary01920 screenB558500Rows01856_01920 :=
  screenB558500Block01856_01888.append screenB558500Block01888_01920

def screenB558500Rows01792_01920 : List CellEndpoint := screenB558500Rows01792_01856++screenB558500Rows01856_01920
theorem screenB558500Block01792_01920 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01792 screenB558500Boundary01920 screenB558500Rows01792_01920 :=
  screenB558500Block01792_01856.append screenB558500Block01856_01920

def screenB558500Rows01920_01984 : List CellEndpoint := screenB558500Rows01920_01952++screenB558500Rows01952_01984
theorem screenB558500Block01920_01984 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01920 screenB558500Boundary01984 screenB558500Rows01920_01984 :=
  screenB558500Block01920_01952.append screenB558500Block01952_01984

def screenB558500Rows01984_02048 : List CellEndpoint := screenB558500Rows01984_02016++screenB558500Rows02016_02048
theorem screenB558500Block01984_02048 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01984 screenB558500Boundary02048 screenB558500Rows01984_02048 :=
  screenB558500Block01984_02016.append screenB558500Block02016_02048

def screenB558500Rows01920_02048 : List CellEndpoint := screenB558500Rows01920_01984++screenB558500Rows01984_02048
theorem screenB558500Block01920_02048 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01920 screenB558500Boundary02048 screenB558500Rows01920_02048 :=
  screenB558500Block01920_01984.append screenB558500Block01984_02048

def screenB558500Rows01792_02048 : List CellEndpoint := screenB558500Rows01792_01920++screenB558500Rows01920_02048
theorem screenB558500Block01792_02048 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01792 screenB558500Boundary02048 screenB558500Rows01792_02048 :=
  screenB558500Block01792_01920.append screenB558500Block01920_02048

def screenB558500Rows01536_02048 : List CellEndpoint := screenB558500Rows01536_01792++screenB558500Rows01792_02048
theorem screenB558500Block01536_02048 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01536 screenB558500Boundary02048 screenB558500Rows01536_02048 :=
  screenB558500Block01536_01792.append screenB558500Block01792_02048

def screenB558500Rows01024_02048 : List CellEndpoint := screenB558500Rows01024_01536++screenB558500Rows01536_02048
theorem screenB558500Block01024_02048 : GridCertificateBlock screenB558500Parameters screenB558500Boundary01024 screenB558500Boundary02048 screenB558500Rows01024_02048 :=
  screenB558500Block01024_01536.append screenB558500Block01536_02048

end V8.RealModel.ScreenGrid
