import V8Math.ScreenB564600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB564600Rows01024_01056 : List CellEndpoint := [
  ⟨4770064,4987176⟩,
  ⟨4769671,4986799⟩,
  ⟨4769278,4986422⟩,
  ⟨4768886,4986045⟩,
  ⟨4768494,4985669⟩,
  ⟨4768103,4985293⟩,
  ⟨4767712,4984917⟩,
  ⟨4767321,4984542⟩,
  ⟨4766931,4984167⟩,
  ⟨4766541,4983792⟩,
  ⟨4766151,4983418⟩,
  ⟨4765761,4983044⟩,
  ⟨4765372,4982671⟩,
  ⟨4764984,4982297⟩,
  ⟨4764595,4981924⟩,
  ⟨4764207,4981552⟩,
  ⟨4763820,4981180⟩,
  ⟨4763432,4980808⟩,
  ⟨4763046,4980436⟩,
  ⟨4762659,4980065⟩,
  ⟨4762273,4979694⟩,
  ⟨4761887,4979323⟩,
  ⟨4761501,4978953⟩,
  ⟨4761116,4978583⟩,
  ⟨4760731,4978213⟩,
  ⟨4760346,4977844⟩,
  ⟨4759962,4977475⟩,
  ⟨4759578,4977107⟩,
  ⟨4759195,4976738⟩,
  ⟨4758811,4976370⟩,
  ⟨4758428,4976003⟩,
  ⟨4758046,4975635⟩
]

theorem screenB564600Block01024_01056 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01024 screenB564600Boundary01056 screenB564600Rows01024_01056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 1024 screenB564600Rows01024_01056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows01056_01088 : List CellEndpoint := [
  ⟨4757664,4975268⟩,
  ⟨4757282,4974901⟩,
  ⟨4756900,4974535⟩,
  ⟨4756519,4974169⟩,
  ⟨4756138,4973803⟩,
  ⟨4755758,4973438⟩,
  ⟨4755377,4973073⟩,
  ⟨4754997,4972708⟩,
  ⟨4754618,4972344⟩,
  ⟨4754239,4971979⟩,
  ⟨4753860,4971616⟩,
  ⟨4753481,4971252⟩,
  ⟨4753103,4970889⟩,
  ⟨4752725,4970526⟩,
  ⟨4752347,4970163⟩,
  ⟨4751970,4969801⟩,
  ⟨4751593,4969439⟩,
  ⟨4751216,4969078⟩,
  ⟨4750840,4968716⟩,
  ⟨4750464,4968355⟩,
  ⟨4750088,4967995⟩,
  ⟨4749713,4967634⟩,
  ⟨4749338,4967274⟩,
  ⟨4748963,4966914⟩,
  ⟨4748589,4966555⟩,
  ⟨4748215,4966196⟩,
  ⟨4747841,4965837⟩,
  ⟨4747467,4965479⟩,
  ⟨4747094,4965120⟩,
  ⟨4746721,4964762⟩,
  ⟨4746349,4964405⟩,
  ⟨4745977,4964047⟩
]

theorem screenB564600Block01056_01088 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01056 screenB564600Boundary01088 screenB564600Rows01056_01088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 1056 screenB564600Rows01056_01088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows01088_01120 : List CellEndpoint := [
  ⟨4745605,4963691⟩,
  ⟨4745233,4963334⟩,
  ⟨4744862,4962977⟩,
  ⟨4744491,4962621⟩,
  ⟨4744121,4962266⟩,
  ⟨4743750,4961910⟩,
  ⟨4743380,4961555⟩,
  ⟨4743011,4961200⟩,
  ⟨4742641,4960845⟩,
  ⟨4742272,4960491⟩,
  ⟨4741903,4960137⟩,
  ⟨4741535,4959784⟩,
  ⟨4741167,4959430⟩,
  ⟨4740799,4959077⟩,
  ⟨4740431,4958724⟩,
  ⟨4740064,4958372⟩,
  ⟨4739697,4958020⟩,
  ⟨4739331,4957668⟩,
  ⟨4738964,4957316⟩,
  ⟨4738598,4956965⟩,
  ⟨4738233,4956614⟩,
  ⟨4737867,4956263⟩,
  ⟨4737502,4955913⟩,
  ⟨4737138,4955562⟩,
  ⟨4736773,4955213⟩,
  ⟨4736409,4954863⟩,
  ⟨4736045,4954514⟩,
  ⟨4735681,4954165⟩,
  ⟨4735318,4953816⟩,
  ⟨4734955,4953468⟩,
  ⟨4734593,4953120⟩,
  ⟨4734230,4952772⟩
]

theorem screenB564600Block01088_01120 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01088 screenB564600Boundary01120 screenB564600Rows01088_01120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 1088 screenB564600Rows01088_01120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows01120_01152 : List CellEndpoint := [
  ⟨4733868,4952424⟩,
  ⟨4733506,4952077⟩,
  ⟨4733145,4951730⟩,
  ⟨4732784,4951383⟩,
  ⟨4732423,4951037⟩,
  ⟨4732062,4950691⟩,
  ⟨4731702,4950345⟩,
  ⟨4731342,4950000⟩,
  ⟨4730982,4949654⟩,
  ⟨4730623,4949309⟩,
  ⟨4730264,4948965⟩,
  ⟨4729905,4948620⟩,
  ⟨4729546,4948276⟩,
  ⟨4729188,4947932⟩,
  ⟨4728830,4947589⟩,
  ⟨4728472,4947246⟩,
  ⟨4728115,4946903⟩,
  ⟨4727758,4946560⟩,
  ⟨4727401,4946218⟩,
  ⟨4727045,4945875⟩,
  ⟨4726688,4945534⟩,
  ⟨4726332,4945192⟩,
  ⟨4725977,4944851⟩,
  ⟨4725621,4944510⟩,
  ⟨4725266,4944169⟩,
  ⟨4724911,4943828⟩,
  ⟨4724557,4943488⟩,
  ⟨4724203,4943148⟩,
  ⟨4723849,4942809⟩,
  ⟨4723495,4942469⟩,
  ⟨4723142,4942130⟩,
  ⟨4722789,4941791⟩
]

theorem screenB564600Block01120_01152 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01120 screenB564600Boundary01152 screenB564600Rows01120_01152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 1120 screenB564600Rows01120_01152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows01152_01184 : List CellEndpoint := [
  ⟨4722436,4941453⟩,
  ⟨4722083,4941114⟩,
  ⟨4721731,4940776⟩,
  ⟨4721379,4940439⟩,
  ⟨4721027,4940101⟩,
  ⟨4720676,4939764⟩,
  ⟨4720325,4939427⟩,
  ⟨4719974,4939090⟩,
  ⟨4719623,4938754⟩,
  ⟨4719273,4938418⟩,
  ⟨4718923,4938082⟩,
  ⟨4718573,4937746⟩,
  ⟨4718224,4937411⟩,
  ⟨4717875,4937076⟩,
  ⟨4717526,4936741⟩,
  ⟨4717177,4936407⟩,
  ⟨4716829,4936072⟩,
  ⟨4716481,4935738⟩,
  ⟨4716133,4935405⟩,
  ⟨4715785,4935071⟩,
  ⟨4715438,4934738⟩,
  ⟨4715091,4934405⟩,
  ⟨4714744,4934072⟩,
  ⟨4714398,4933740⟩,
  ⟨4714052,4933408⟩,
  ⟨4713706,4933076⟩,
  ⟨4713360,4932744⟩,
  ⟨4713015,4932413⟩,
  ⟨4712670,4932082⟩,
  ⟨4712325,4931751⟩,
  ⟨4711980,4931420⟩,
  ⟨4711636,4931090⟩
]

theorem screenB564600Block01152_01184 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01152 screenB564600Boundary01184 screenB564600Rows01152_01184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 1152 screenB564600Rows01152_01184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows01184_01216 : List CellEndpoint := [
  ⟨4711292,4930760⟩,
  ⟨4710948,4930430⟩,
  ⟨4710605,4930100⟩,
  ⟨4710261,4929771⟩,
  ⟨4709918,4929442⟩,
  ⟨4709576,4929113⟩,
  ⟨4709233,4928785⟩,
  ⟨4708891,4928456⟩,
  ⟨4708549,4928128⟩,
  ⟨4708208,4927801⟩,
  ⟨4707866,4927473⟩,
  ⟨4707525,4927146⟩,
  ⟨4707184,4926819⟩,
  ⟨4706844,4926492⟩,
  ⟨4706503,4926166⟩,
  ⟨4706163,4925839⟩,
  ⟨4705823,4925513⟩,
  ⟨4705484,4925188⟩,
  ⟨4705144,4924862⟩,
  ⟨4704805,4924537⟩,
  ⟨4704467,4924212⟩,
  ⟨4704128,4923887⟩,
  ⟨4703790,4923563⟩,
  ⟨4703452,4923238⟩,
  ⟨4703114,4922914⟩,
  ⟨4702777,4922591⟩,
  ⟨4702439,4922267⟩,
  ⟨4702102,4921944⟩,
  ⟨4701766,4921621⟩,
  ⟨4701429,4921298⟩,
  ⟨4701093,4920976⟩,
  ⟨4700757,4920653⟩
]

theorem screenB564600Block01184_01216 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01184 screenB564600Boundary01216 screenB564600Rows01184_01216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 1184 screenB564600Rows01184_01216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows01216_01248 : List CellEndpoint := [
  ⟨4700421,4920331⟩,
  ⟨4700086,4920010⟩,
  ⟨4699751,4919688⟩,
  ⟨4699416,4919367⟩,
  ⟨4699081,4919046⟩,
  ⟨4698747,4918725⟩,
  ⟨4698413,4918404⟩,
  ⟨4698079,4918084⟩,
  ⟨4697745,4917764⟩,
  ⟨4697411,4917444⟩,
  ⟨4697078,4917125⟩,
  ⟨4696745,4916805⟩,
  ⟨4696413,4916486⟩,
  ⟨4696080,4916167⟩,
  ⟨4695748,4915849⟩,
  ⟨4695416,4915530⟩,
  ⟨4695084,4915212⟩,
  ⟨4694753,4914894⟩,
  ⟨4694422,4914576⟩,
  ⟨4694091,4914259⟩,
  ⟨4693760,4913942⟩,
  ⟨4693430,4913625⟩,
  ⟨4693099,4913308⟩,
  ⟨4692769,4912992⟩,
  ⟨4692440,4912675⟩,
  ⟨4692110,4912359⟩,
  ⟨4691781,4912044⟩,
  ⟨4691452,4911728⟩,
  ⟨4691123,4911413⟩,
  ⟨4690795,4911098⟩,
  ⟨4690467,4910783⟩,
  ⟨4690138,4910468⟩
]

theorem screenB564600Block01216_01248 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01216 screenB564600Boundary01248 screenB564600Rows01216_01248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 1216 screenB564600Rows01216_01248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows01248_01280 : List CellEndpoint := [
  ⟨4689811,4910154⟩,
  ⟨4689483,4909840⟩,
  ⟨4689156,4909526⟩,
  ⟨4688829,4909212⟩,
  ⟨4688502,4908899⟩,
  ⟨4688175,4908586⟩,
  ⟨4687849,4908273⟩,
  ⟨4687523,4907960⟩,
  ⟨4687197,4907647⟩,
  ⟨4686871,4907335⟩,
  ⟨4686546,4907023⟩,
  ⟨4686221,4906711⟩,
  ⟨4685896,4906400⟩,
  ⟨4685571,4906088⟩,
  ⟨4685247,4905777⟩,
  ⟨4684923,4905466⟩,
  ⟨4684599,4905156⟩,
  ⟨4684275,4904845⟩,
  ⟨4683952,4904535⟩,
  ⟨4683628,4904225⟩,
  ⟨4683305,4903915⟩,
  ⟨4682982,4903606⟩,
  ⟨4682660,4903296⟩,
  ⟨4682338,4902987⟩,
  ⟨4682015,4902678⟩,
  ⟨4681694,4902370⟩,
  ⟨4681372,4902061⟩,
  ⟨4681051,4901753⟩,
  ⟨4680729,4901445⟩,
  ⟨4680408,4901137⟩,
  ⟨4680088,4900830⟩,
  ⟨4679767,4900522⟩
]

theorem screenB564600Block01248_01280 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01248 screenB564600Boundary01280 screenB564600Rows01248_01280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 1248 screenB564600Rows01248_01280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows01280_01312 : List CellEndpoint := [
  ⟨4679447,4900215⟩,
  ⟨4679127,4899908⟩,
  ⟨4678807,4899602⟩,
  ⟨4678488,4899295⟩,
  ⟨4678168,4898989⟩,
  ⟨4677849,4898683⟩,
  ⟨4677530,4898377⟩,
  ⟨4677212,4898072⟩,
  ⟨4676893,4897767⟩,
  ⟨4676575,4897462⟩,
  ⟨4676257,4897157⟩,
  ⟨4675939,4896852⟩,
  ⟨4675622,4896548⟩,
  ⟨4675305,4896243⟩,
  ⟨4674988,4895939⟩,
  ⟨4674671,4895636⟩,
  ⟨4674354,4895332⟩,
  ⟨4674038,4895029⟩,
  ⟨4673722,4894725⟩,
  ⟨4673406,4894423⟩,
  ⟨4673090,4894120⟩,
  ⟨4672774,4893817⟩,
  ⟨4672459,4893515⟩,
  ⟨4672144,4893213⟩,
  ⟨4671829,4892911⟩,
  ⟨4671515,4892610⟩,
  ⟨4671200,4892308⟩,
  ⟨4670886,4892007⟩,
  ⟨4670572,4891706⟩,
  ⟨4670258,4891405⟩,
  ⟨4669945,4891105⟩,
  ⟨4669632,4890804⟩
]

theorem screenB564600Block01280_01312 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01280 screenB564600Boundary01312 screenB564600Rows01280_01312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 1280 screenB564600Rows01280_01312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows01312_01344 : List CellEndpoint := [
  ⟨4669319,4890504⟩,
  ⟨4669006,4890204⟩,
  ⟨4668693,4889904⟩,
  ⟨4668381,4889605⟩,
  ⟨4668069,4889306⟩,
  ⟨4667757,4889006⟩,
  ⟨4667445,4888708⟩,
  ⟨4667133,4888409⟩,
  ⟨4666822,4888110⟩,
  ⟨4666511,4887812⟩,
  ⟨4666200,4887514⟩,
  ⟨4665889,4887216⟩,
  ⟨4665579,4886919⟩,
  ⟨4665269,4886621⟩,
  ⟨4664959,4886324⟩,
  ⟨4664649,4886027⟩,
  ⟨4664339,4885730⟩,
  ⟨4664030,4885434⟩,
  ⟨4663721,4885137⟩,
  ⟨4663412,4884841⟩,
  ⟨4663103,4884545⟩,
  ⟨4662794,4884249⟩,
  ⟨4662486,4883954⟩,
  ⟨4662178,4883658⟩,
  ⟨4661870,4883363⟩,
  ⟨4661562,4883068⟩,
  ⟨4661255,4882774⟩,
  ⟨4660948,4882479⟩,
  ⟨4660641,4882185⟩,
  ⟨4660334,4881891⟩,
  ⟨4660027,4881597⟩,
  ⟨4659721,4881303⟩
]

theorem screenB564600Block01312_01344 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01312 screenB564600Boundary01344 screenB564600Rows01312_01344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 1312 screenB564600Rows01312_01344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows01344_01376 : List CellEndpoint := [
  ⟨4659414,4881009⟩,
  ⟨4659108,4880716⟩,
  ⟨4658803,4880423⟩,
  ⟨4658497,4880130⟩,
  ⟨4658192,4879837⟩,
  ⟨4657887,4879545⟩,
  ⟨4657582,4879253⟩,
  ⟨4657277,4878960⟩,
  ⟨4656972,4878668⟩,
  ⟨4656668,4878377⟩,
  ⟨4656364,4878085⟩,
  ⟨4656060,4877794⟩,
  ⟨4655756,4877503⟩,
  ⟨4655453,4877212⟩,
  ⟨4655149,4876921⟩,
  ⟨4654846,4876631⟩,
  ⟨4654543,4876340⟩,
  ⟨4654241,4876050⟩,
  ⟨4653938,4875760⟩,
  ⟨4653636,4875471⟩,
  ⟨4653334,4875181⟩,
  ⟨4653032,4874892⟩,
  ⟨4652730,4874602⟩,
  ⟨4652429,4874314⟩,
  ⟨4652127,4874025⟩,
  ⟨4651826,4873736⟩,
  ⟨4651525,4873448⟩,
  ⟨4651225,4873160⟩,
  ⟨4650924,4872872⟩,
  ⟨4650624,4872584⟩,
  ⟨4650324,4872296⟩,
  ⟨4650024,4872009⟩
]

theorem screenB564600Block01344_01376 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01344 screenB564600Boundary01376 screenB564600Rows01344_01376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 1344 screenB564600Rows01344_01376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows01376_01408 : List CellEndpoint := [
  ⟨4649724,4871722⟩,
  ⟨4649425,4871435⟩,
  ⟨4649126,4871148⟩,
  ⟨4648827,4870861⟩,
  ⟨4648528,4870575⟩,
  ⟨4648229,4870289⟩,
  ⟨4647931,4870003⟩,
  ⟨4647632,4869717⟩,
  ⟨4647334,4869431⟩,
  ⟨4647036,4869146⟩,
  ⟨4646739,4868860⟩,
  ⟨4646441,4868575⟩,
  ⟨4646144,4868290⟩,
  ⟨4645847,4868005⟩,
  ⟨4645550,4867721⟩,
  ⟨4645253,4867437⟩,
  ⟨4644957,4867152⟩,
  ⟨4644660,4866869⟩,
  ⟨4644364,4866585⟩,
  ⟨4644068,4866301⟩,
  ⟨4643773,4866018⟩,
  ⟨4643477,4865735⟩,
  ⟨4643182,4865452⟩,
  ⟨4642887,4865169⟩,
  ⟨4642592,4864886⟩,
  ⟨4642297,4864604⟩,
  ⟨4642002,4864321⟩,
  ⟨4641708,4864039⟩,
  ⟨4641414,4863757⟩,
  ⟨4641120,4863476⟩,
  ⟨4640826,4863194⟩,
  ⟨4640532,4862913⟩
]

theorem screenB564600Block01376_01408 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01376 screenB564600Boundary01408 screenB564600Rows01376_01408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 1376 screenB564600Rows01376_01408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows01408_01440 : List CellEndpoint := [
  ⟨4640239,4862632⟩,
  ⟨4639946,4862351⟩,
  ⟨4639653,4862070⟩,
  ⟨4639360,4861789⟩,
  ⟨4639067,4861509⟩,
  ⟨4638775,4861229⟩,
  ⟨4638482,4860948⟩,
  ⟨4638190,4860669⟩,
  ⟨4637898,4860389⟩,
  ⟨4637607,4860109⟩,
  ⟨4637315,4859830⟩,
  ⟨4637024,4859551⟩,
  ⟨4636733,4859272⟩,
  ⟨4636442,4858993⟩,
  ⟨4636151,4858715⟩,
  ⟨4635860,4858436⟩,
  ⟨4635570,4858158⟩,
  ⟨4635280,4857880⟩,
  ⟨4634990,4857602⟩,
  ⟨4634700,4857324⟩,
  ⟨4634410,4857047⟩,
  ⟨4634121,4856769⟩,
  ⟨4633832,4856492⟩,
  ⟨4633543,4856215⟩,
  ⟨4633254,4855938⟩,
  ⟨4632965,4855662⟩,
  ⟨4632676,4855385⟩,
  ⟨4632388,4855109⟩,
  ⟨4632100,4854833⟩,
  ⟨4631812,4854557⟩,
  ⟨4631524,4854281⟩,
  ⟨4631236,4854006⟩
]

theorem screenB564600Block01408_01440 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01408 screenB564600Boundary01440 screenB564600Rows01408_01440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 1408 screenB564600Rows01408_01440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows01440_01472 : List CellEndpoint := [
  ⟨4630949,4853730⟩,
  ⟨4630662,4853455⟩,
  ⟨4630375,4853180⟩,
  ⟨4630088,4852905⟩,
  ⟨4629801,4852631⟩,
  ⟨4629515,4852356⟩,
  ⟨4629228,4852082⟩,
  ⟨4628942,4851808⟩,
  ⟨4628656,4851534⟩,
  ⟨4628370,4851260⟩,
  ⟨4628085,4850986⟩,
  ⟨4627799,4850713⟩,
  ⟨4627514,4850440⟩,
  ⟨4627229,4850166⟩,
  ⟨4626944,4849894⟩,
  ⟨4626659,4849621⟩,
  ⟨4626375,4849348⟩,
  ⟨4626091,4849076⟩,
  ⟨4625806,4848804⟩,
  ⟨4625522,4848531⟩,
  ⟨4625239,4848260⟩,
  ⟨4624955,4847988⟩,
  ⟨4624671,4847716⟩,
  ⟨4624388,4847445⟩,
  ⟨4624105,4847174⟩,
  ⟨4623822,4846903⟩,
  ⟨4623539,4846632⟩,
  ⟨4623257,4846361⟩,
  ⟨4622974,4846091⟩,
  ⟨4622692,4845820⟩,
  ⟨4622410,4845550⟩,
  ⟨4622128,4845280⟩
]

theorem screenB564600Block01440_01472 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01440 screenB564600Boundary01472 screenB564600Rows01440_01472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 1440 screenB564600Rows01440_01472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows01472_01504 : List CellEndpoint := [
  ⟨4621847,4845010⟩,
  ⟨4621565,4844741⟩,
  ⟨4621284,4844471⟩,
  ⟨4621003,4844202⟩,
  ⟨4620722,4843933⟩,
  ⟨4620441,4843664⟩,
  ⟨4620160,4843395⟩,
  ⟨4619880,4843126⟩,
  ⟨4619599,4842858⟩,
  ⟨4619319,4842589⟩,
  ⟨4619039,4842321⟩,
  ⟨4618760,4842053⟩,
  ⟨4618480,4841785⟩,
  ⟨4618200,4841518⟩,
  ⟨4617921,4841250⟩,
  ⟨4617642,4840983⟩,
  ⟨4617363,4840716⟩,
  ⟨4617084,4840449⟩,
  ⟨4616806,4840182⟩,
  ⟨4616528,4839915⟩,
  ⟨4616249,4839649⟩,
  ⟨4615971,4839382⟩,
  ⟨4615693,4839116⟩,
  ⟨4615416,4838850⟩,
  ⟨4615138,4838584⟩,
  ⟨4614861,4838319⟩,
  ⟨4614583,4838053⟩,
  ⟨4614306,4837788⟩,
  ⟨4614030,4837523⟩,
  ⟨4613753,4837258⟩,
  ⟨4613476,4836993⟩,
  ⟨4613200,4836728⟩
]

theorem screenB564600Block01472_01504 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01472 screenB564600Boundary01504 screenB564600Rows01472_01504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 1472 screenB564600Rows01472_01504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows01504_01536 : List CellEndpoint := [
  ⟨4612924,4836463⟩,
  ⟨4612648,4836199⟩,
  ⟨4612372,4835935⟩,
  ⟨4612096,4835671⟩,
  ⟨4611821,4835407⟩,
  ⟨4611545,4835143⟩,
  ⟨4611270,4834880⟩,
  ⟨4610995,4834616⟩,
  ⟨4610720,4834353⟩,
  ⟨4610446,4834090⟩,
  ⟨4610171,4833827⟩,
  ⟨4609897,4833564⟩,
  ⟨4609623,4833302⟩,
  ⟨4609348,4833039⟩,
  ⟨4609075,4832777⟩,
  ⟨4608801,4832515⟩,
  ⟨4608527,4832253⟩,
  ⟨4608254,4831991⟩,
  ⟨4607981,4831729⟩,
  ⟨4607708,4831468⟩,
  ⟨4607435,4831207⟩,
  ⟨4607162,4830945⟩,
  ⟨4606890,4830684⟩,
  ⟨4606617,4830424⟩,
  ⟨4606345,4830163⟩,
  ⟨4606073,4829902⟩,
  ⟨4605801,4829642⟩,
  ⟨4605529,4829382⟩,
  ⟨4605258,4829122⟩,
  ⟨4604986,4828862⟩,
  ⟨4604715,4828602⟩,
  ⟨4604444,4828342⟩
]

theorem screenB564600Block01504_01536 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01504 screenB564600Boundary01536 screenB564600Rows01504_01536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 1504 screenB564600Rows01504_01536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows01536_01568 : List CellEndpoint := [
  ⟨4604173,4828083⟩,
  ⟨4603902,4827824⟩,
  ⟨4603632,4827565⟩,
  ⟨4603361,4827306⟩,
  ⟨4603091,4827047⟩,
  ⟨4602821,4826788⟩,
  ⟨4602551,4826530⟩,
  ⟨4602281,4826271⟩,
  ⟨4602012,4826013⟩,
  ⟨4601742,4825755⟩,
  ⟨4601473,4825497⟩,
  ⟨4601204,4825239⟩,
  ⟨4600935,4824982⟩,
  ⟨4600666,4824724⟩,
  ⟨4600397,4824467⟩,
  ⟨4600129,4824210⟩,
  ⟨4599860,4823953⟩,
  ⟨4599592,4823696⟩,
  ⟨4599324,4823440⟩,
  ⟨4599056,4823183⟩,
  ⟨4598789,4822927⟩,
  ⟨4598521,4822671⟩,
  ⟨4598254,4822414⟩,
  ⟨4597986,4822159⟩,
  ⟨4597719,4821903⟩,
  ⟨4597452,4821647⟩,
  ⟨4597186,4821392⟩,
  ⟨4596919,4821136⟩,
  ⟨4596652,4820881⟩,
  ⟨4596386,4820626⟩,
  ⟨4596120,4820372⟩,
  ⟨4595854,4820117⟩
]

theorem screenB564600Block01536_01568 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01536 screenB564600Boundary01568 screenB564600Rows01536_01568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 1536 screenB564600Rows01536_01568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows01568_01600 : List CellEndpoint := [
  ⟨4595588,4819862⟩,
  ⟨4595322,4819608⟩,
  ⟨4595057,4819354⟩,
  ⟨4594791,4819100⟩,
  ⟨4594526,4818846⟩,
  ⟨4594261,4818592⟩,
  ⟨4593996,4818338⟩,
  ⟨4593732,4818085⟩,
  ⟨4593467,4817831⟩,
  ⟨4593202,4817578⟩,
  ⟨4592938,4817325⟩,
  ⟨4592674,4817072⟩,
  ⟨4592410,4816819⟩,
  ⟨4592146,4816567⟩,
  ⟨4591882,4816314⟩,
  ⟨4591619,4816062⟩,
  ⟨4591356,4815810⟩,
  ⟨4591092,4815558⟩,
  ⟨4590829,4815306⟩,
  ⟨4590566,4815054⟩,
  ⟨4590304,4814803⟩,
  ⟨4590041,4814551⟩,
  ⟨4589778,4814300⟩,
  ⟨4589516,4814049⟩,
  ⟨4589254,4813798⟩,
  ⟨4588992,4813547⟩,
  ⟨4588730,4813296⟩,
  ⟨4588468,4813046⟩,
  ⟨4588207,4812795⟩,
  ⟨4587945,4812545⟩,
  ⟨4587684,4812295⟩,
  ⟨4587423,4812045⟩
]

theorem screenB564600Block01568_01600 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01568 screenB564600Boundary01600 screenB564600Rows01568_01600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 1568 screenB564600Rows01568_01600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows01600_01632 : List CellEndpoint := [
  ⟨4587162,4811795⟩,
  ⟨4586901,4811545⟩,
  ⟨4586640,4811296⟩,
  ⟨4586380,4811046⟩,
  ⟨4586120,4810797⟩,
  ⟨4585859,4810548⟩,
  ⟨4585599,4810299⟩,
  ⟨4585339,4810050⟩,
  ⟨4585080,4809801⟩,
  ⟨4584820,4809553⟩,
  ⟨4584560,4809304⟩,
  ⟨4584301,4809056⟩,
  ⟨4584042,4808808⟩,
  ⟨4583783,4808560⟩,
  ⟨4583524,4808312⟩,
  ⟨4583265,4808065⟩,
  ⟨4583007,4807817⟩,
  ⟨4582748,4807570⟩,
  ⟨4582490,4807322⟩,
  ⟨4582232,4807075⟩,
  ⟨4581974,4806828⟩,
  ⟨4581716,4806581⟩,
  ⟨4581458,4806335⟩,
  ⟨4581200,4806088⟩,
  ⟨4580943,4805842⟩,
  ⟨4580686,4805595⟩,
  ⟨4580429,4805349⟩,
  ⟨4580172,4805103⟩,
  ⟨4579915,4804857⟩,
  ⟨4579658,4804612⟩,
  ⟨4579401,4804366⟩,
  ⟨4579145,4804121⟩
]

theorem screenB564600Block01600_01632 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01600 screenB564600Boundary01632 screenB564600Rows01600_01632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 1600 screenB564600Rows01600_01632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows01632_01664 : List CellEndpoint := [
  ⟨4578889,4803875⟩,
  ⟨4578633,4803630⟩,
  ⟨4578377,4803385⟩,
  ⟨4578121,4803140⟩,
  ⟨4577865,4802895⟩,
  ⟨4577609,4802651⟩,
  ⟨4577354,4802406⟩,
  ⟨4577099,4802162⟩,
  ⟨4576844,4801918⟩,
  ⟨4576589,4801674⟩,
  ⟨4576334,4801430⟩,
  ⟨4576079,4801186⟩,
  ⟨4575824,4800942⟩,
  ⟨4575570,4800699⟩,
  ⟨4575316,4800455⟩,
  ⟨4575062,4800212⟩,
  ⟨4574808,4799969⟩,
  ⟨4574554,4799726⟩,
  ⟨4574300,4799483⟩,
  ⟨4574046,4799240⟩,
  ⟨4573793,4798998⟩,
  ⟨4573540,4798755⟩,
  ⟨4573286,4798513⟩,
  ⟨4573033,4798271⟩,
  ⟨4572781,4798029⟩,
  ⟨4572528,4797787⟩,
  ⟨4572275,4797545⟩,
  ⟨4572023,4797304⟩,
  ⟨4571770,4797062⟩,
  ⟨4571518,4796821⟩,
  ⟨4571266,4796580⟩,
  ⟨4571014,4796338⟩
]

theorem screenB564600Block01632_01664 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01632 screenB564600Boundary01664 screenB564600Rows01632_01664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 1632 screenB564600Rows01632_01664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows01664_01696 : List CellEndpoint := [
  ⟨4570763,4796097⟩,
  ⟨4570511,4795857⟩,
  ⟨4570259,4795616⟩,
  ⟨4570008,4795375⟩,
  ⟨4569757,4795135⟩,
  ⟨4569506,4794895⟩,
  ⟨4569255,4794655⟩,
  ⟨4569004,4794415⟩,
  ⟨4568753,4794175⟩,
  ⟨4568503,4793935⟩,
  ⟨4568252,4793695⟩,
  ⟨4568002,4793456⟩,
  ⟨4567752,4793216⟩,
  ⟨4567502,4792977⟩,
  ⟨4567252,4792738⟩,
  ⟨4567003,4792499⟩,
  ⟨4566753,4792260⟩,
  ⟨4566504,4792022⟩,
  ⟨4566254,4791783⟩,
  ⟨4566005,4791544⟩,
  ⟨4565756,4791306⟩,
  ⟨4565507,4791068⟩,
  ⟨4565258,4790830⟩,
  ⟨4565010,4790592⟩,
  ⟨4564761,4790354⟩,
  ⟨4564513,4790117⟩,
  ⟨4564265,4789879⟩,
  ⟨4564017,4789642⟩,
  ⟨4563769,4789404⟩,
  ⟨4563521,4789167⟩,
  ⟨4563273,4788930⟩,
  ⟨4563026,4788693⟩
]

theorem screenB564600Block01664_01696 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01664 screenB564600Boundary01696 screenB564600Rows01664_01696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 1664 screenB564600Rows01664_01696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows01696_01728 : List CellEndpoint := [
  ⟨4562778,4788457⟩,
  ⟨4562531,4788220⟩,
  ⟨4562284,4787983⟩,
  ⟨4562037,4787747⟩,
  ⟨4561790,4787511⟩,
  ⟨4561543,4787275⟩,
  ⟨4561296,4787039⟩,
  ⟨4561050,4786803⟩,
  ⟨4560804,4786567⟩,
  ⟨4560557,4786331⟩,
  ⟨4560311,4786096⟩,
  ⟨4560065,4785861⟩,
  ⟨4559820,4785625⟩,
  ⟨4559574,4785390⟩,
  ⟨4559328,4785155⟩,
  ⟨4559083,4784921⟩,
  ⟨4558838,4784686⟩,
  ⟨4558592,4784451⟩,
  ⟨4558347,4784217⟩,
  ⟨4558102,4783982⟩,
  ⟨4557858,4783748⟩,
  ⟨4557613,4783514⟩,
  ⟨4557368,4783280⟩,
  ⟨4557124,4783046⟩,
  ⟨4556880,4782813⟩,
  ⟨4556636,4782579⟩,
  ⟨4556392,4782346⟩,
  ⟨4556148,4782112⟩,
  ⟨4555904,4781879⟩,
  ⟨4555660,4781646⟩,
  ⟨4555417,4781413⟩,
  ⟨4555174,4781180⟩
]

theorem screenB564600Block01696_01728 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01696 screenB564600Boundary01728 screenB564600Rows01696_01728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 1696 screenB564600Rows01696_01728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows01728_01760 : List CellEndpoint := [
  ⟨4554930,4780947⟩,
  ⟨4554687,4780715⟩,
  ⟨4554444,4780482⟩,
  ⟨4554202,4780250⟩,
  ⟨4553959,4780018⟩,
  ⟨4553716,4779786⟩,
  ⟨4553474,4779554⟩,
  ⟨4553231,4779322⟩,
  ⟨4552989,4779090⟩,
  ⟨4552747,4778859⟩,
  ⟨4552505,4778627⟩,
  ⟨4552263,4778396⟩,
  ⟨4552022,4778164⟩,
  ⟨4551780,4777933⟩,
  ⟨4551539,4777702⟩,
  ⟨4551297,4777472⟩,
  ⟨4551056,4777241⟩,
  ⟨4550815,4777010⟩,
  ⟨4550574,4776780⟩,
  ⟨4550333,4776549⟩,
  ⟨4550093,4776319⟩,
  ⟨4549852,4776089⟩,
  ⟨4549612,4775859⟩,
  ⟨4549372,4775629⟩,
  ⟨4549131,4775399⟩,
  ⟨4548891,4775170⟩,
  ⟨4548651,4774940⟩,
  ⟨4548412,4774711⟩,
  ⟨4548172,4774481⟩,
  ⟨4547932,4774252⟩,
  ⟨4547693,4774023⟩,
  ⟨4547454,4773794⟩
]

theorem screenB564600Block01728_01760 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01728 screenB564600Boundary01760 screenB564600Rows01728_01760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 1728 screenB564600Rows01728_01760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows01760_01792 : List CellEndpoint := [
  ⟨4547214,4773565⟩,
  ⟨4546975,4773337⟩,
  ⟨4546737,4773108⟩,
  ⟨4546498,4772880⟩,
  ⟨4546259,4772651⟩,
  ⟨4546020,4772423⟩,
  ⟨4545782,4772195⟩,
  ⟨4545544,4771967⟩,
  ⟨4545306,4771739⟩,
  ⟨4545067,4771512⟩,
  ⟨4544830,4771284⟩,
  ⟨4544592,4771056⟩,
  ⟨4544354,4770829⟩,
  ⟨4544116,4770602⟩,
  ⟨4543879,4770375⟩,
  ⟨4543642,4770148⟩,
  ⟨4543404,4769921⟩,
  ⟨4543167,4769694⟩,
  ⟨4542930,4769467⟩,
  ⟨4542694,4769241⟩,
  ⟨4542457,4769014⟩,
  ⟨4542220,4768788⟩,
  ⟨4541984,4768562⟩,
  ⟨4541747,4768336⟩,
  ⟨4541511,4768110⟩,
  ⟨4541275,4767884⟩,
  ⟨4541039,4767658⟩,
  ⟨4540803,4767432⟩,
  ⟨4540568,4767207⟩,
  ⟨4540332,4766982⟩,
  ⟨4540096,4766756⟩,
  ⟨4539861,4766531⟩
]

theorem screenB564600Block01760_01792 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01760 screenB564600Boundary01792 screenB564600Rows01760_01792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 1760 screenB564600Rows01760_01792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows01792_01824 : List CellEndpoint := [
  ⟨4539626,4766306⟩,
  ⟨4539391,4766081⟩,
  ⟨4539156,4765856⟩,
  ⟨4538921,4765632⟩,
  ⟨4538686,4765407⟩,
  ⟨4538451,4765183⟩,
  ⟨4538217,4764958⟩,
  ⟨4537982,4764734⟩,
  ⟨4537748,4764510⟩,
  ⟨4537514,4764286⟩,
  ⟨4537280,4764062⟩,
  ⟨4537046,4763838⟩,
  ⟨4536812,4763615⟩,
  ⟨4536578,4763391⟩,
  ⟨4536345,4763168⟩,
  ⟨4536111,4762944⟩,
  ⟨4535878,4762721⟩,
  ⟨4535644,4762498⟩,
  ⟨4535411,4762275⟩,
  ⟨4535178,4762052⟩,
  ⟨4534945,4761829⟩,
  ⟨4534713,4761607⟩,
  ⟨4534480,4761384⟩,
  ⟨4534247,4761162⟩,
  ⟨4534015,4760940⟩,
  ⟨4533783,4760717⟩,
  ⟨4533551,4760495⟩,
  ⟨4533318,4760273⟩,
  ⟨4533087,4760052⟩,
  ⟨4532855,4759830⟩,
  ⟨4532623,4759608⟩,
  ⟨4532391,4759387⟩
]

theorem screenB564600Block01792_01824 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01792 screenB564600Boundary01824 screenB564600Rows01792_01824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 1792 screenB564600Rows01792_01824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows01824_01856 : List CellEndpoint := [
  ⟨4532160,4759165⟩,
  ⟨4531928,4758944⟩,
  ⟨4531697,4758723⟩,
  ⟨4531466,4758502⟩,
  ⟨4531235,4758281⟩,
  ⟨4531004,4758060⟩,
  ⟨4530773,4757839⟩,
  ⟨4530543,4757619⟩,
  ⟨4530312,4757398⟩,
  ⟨4530082,4757178⟩,
  ⟨4529851,4756957⟩,
  ⟨4529621,4756737⟩,
  ⟨4529391,4756517⟩,
  ⟨4529161,4756297⟩,
  ⟨4528931,4756077⟩,
  ⟨4528701,4755858⟩,
  ⟨4528472,4755638⟩,
  ⟨4528242,4755419⟩,
  ⟨4528013,4755199⟩,
  ⟨4527783,4754980⟩,
  ⟨4527554,4754761⟩,
  ⟨4527325,4754542⟩,
  ⟨4527096,4754323⟩,
  ⟨4526867,4754104⟩,
  ⟨4526639,4753885⟩,
  ⟨4526410,4753666⟩,
  ⟨4526181,4753448⟩,
  ⟨4525953,4753229⟩,
  ⟨4525725,4753011⟩,
  ⟨4525497,4752793⟩,
  ⟨4525268,4752575⟩,
  ⟨4525041,4752357⟩
]

theorem screenB564600Block01824_01856 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01824 screenB564600Boundary01856 screenB564600Rows01824_01856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 1824 screenB564600Rows01824_01856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows01856_01888 : List CellEndpoint := [
  ⟨4524813,4752139⟩,
  ⟨4524585,4751921⟩,
  ⟨4524357,4751704⟩,
  ⟨4524130,4751486⟩,
  ⟨4523902,4751269⟩,
  ⟨4523675,4751051⟩,
  ⟨4523448,4750834⟩,
  ⟨4523221,4750617⟩,
  ⟨4522994,4750400⟩,
  ⟨4522767,4750183⟩,
  ⟨4522540,4749966⟩,
  ⟨4522314,4749749⟩,
  ⟨4522087,4749533⟩,
  ⟨4521861,4749316⟩,
  ⟨4521635,4749100⟩,
  ⟨4521408,4748884⟩,
  ⟨4521182,4748668⟩,
  ⟨4520956,4748452⟩,
  ⟨4520731,4748236⟩,
  ⟨4520505,4748020⟩,
  ⟨4520279,4747804⟩,
  ⟨4520054,4747588⟩,
  ⟨4519828,4747373⟩,
  ⟨4519603,4747157⟩,
  ⟨4519378,4746942⟩,
  ⟨4519153,4746727⟩,
  ⟨4518928,4746512⟩,
  ⟨4518703,4746297⟩,
  ⟨4518478,4746082⟩,
  ⟨4518254,4745867⟩,
  ⟨4518029,4745653⟩,
  ⟨4517805,4745438⟩
]

theorem screenB564600Block01856_01888 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01856 screenB564600Boundary01888 screenB564600Rows01856_01888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 1856 screenB564600Rows01856_01888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows01888_01920 : List CellEndpoint := [
  ⟨4517580,4745223⟩,
  ⟨4517356,4745009⟩,
  ⟨4517132,4744795⟩,
  ⟨4516908,4744581⟩,
  ⟨4516684,4744367⟩,
  ⟨4516460,4744153⟩,
  ⟨4516237,4743939⟩,
  ⟨4516013,4743725⟩,
  ⟨4515790,4743511⟩,
  ⟨4515566,4743298⟩,
  ⟨4515343,4743084⟩,
  ⟨4515120,4742871⟩,
  ⟨4514897,4742658⟩,
  ⟨4514674,4742445⟩,
  ⟨4514451,4742232⟩,
  ⟨4514229,4742019⟩,
  ⟨4514006,4741806⟩,
  ⟨4513784,4741593⟩,
  ⟨4513561,4741381⟩,
  ⟨4513339,4741168⟩,
  ⟨4513117,4740956⟩,
  ⟨4512895,4740744⟩,
  ⟨4512673,4740531⟩,
  ⟨4512451,4740319⟩,
  ⟨4512229,4740107⟩,
  ⟨4512008,4739895⟩,
  ⟨4511786,4739684⟩,
  ⟨4511565,4739472⟩,
  ⟨4511343,4739260⟩,
  ⟨4511122,4739049⟩,
  ⟨4510901,4738837⟩,
  ⟨4510680,4738626⟩
]

theorem screenB564600Block01888_01920 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01888 screenB564600Boundary01920 screenB564600Rows01888_01920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 1888 screenB564600Rows01888_01920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows01920_01952 : List CellEndpoint := [
  ⟨4510459,4738415⟩,
  ⟨4510238,4738204⟩,
  ⟨4510018,4737993⟩,
  ⟨4509797,4737782⟩,
  ⟨4509577,4737571⟩,
  ⟨4509356,4737361⟩,
  ⟨4509136,4737150⟩,
  ⟨4508916,4736940⟩,
  ⟨4508696,4736729⟩,
  ⟨4508476,4736519⟩,
  ⟨4508256,4736309⟩,
  ⟨4508036,4736099⟩,
  ⟨4507817,4735889⟩,
  ⟨4507597,4735679⟩,
  ⟨4507378,4735469⟩,
  ⟨4507158,4735259⟩,
  ⟨4506939,4735050⟩,
  ⟨4506720,4734840⟩,
  ⟨4506501,4734631⟩,
  ⟨4506282,4734422⟩,
  ⟨4506063,4734213⟩,
  ⟨4505844,4734004⟩,
  ⟨4505626,4733795⟩,
  ⟨4505407,4733586⟩,
  ⟨4505189,4733377⟩,
  ⟨4504971,4733168⟩,
  ⟨4504752,4732960⟩,
  ⟨4504534,4732751⟩,
  ⟨4504316,4732543⟩,
  ⟨4504098,4732335⟩,
  ⟨4503881,4732126⟩,
  ⟨4503663,4731918⟩
]

theorem screenB564600Block01920_01952 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01920 screenB564600Boundary01952 screenB564600Rows01920_01952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 1920 screenB564600Rows01920_01952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows01952_01984 : List CellEndpoint := [
  ⟨4503445,4731710⟩,
  ⟨4503228,4731502⟩,
  ⟨4503011,4731295⟩,
  ⟨4502793,4731087⟩,
  ⟨4502576,4730879⟩,
  ⟨4502359,4730672⟩,
  ⟨4502142,4730464⟩,
  ⟨4501925,4730257⟩,
  ⟨4501708,4730050⟩,
  ⟨4501492,4729843⟩,
  ⟨4501275,4729636⟩,
  ⟨4501059,4729429⟩,
  ⟨4500842,4729222⟩,
  ⟨4500626,4729015⟩,
  ⟨4500410,4728809⟩,
  ⟨4500194,4728602⟩,
  ⟨4499978,4728396⟩,
  ⟨4499762,4728189⟩,
  ⟨4499546,4727983⟩,
  ⟨4499331,4727777⟩,
  ⟨4499115,4727571⟩,
  ⟨4498900,4727365⟩,
  ⟨4498684,4727159⟩,
  ⟨4498469,4726953⟩,
  ⟨4498254,4726748⟩,
  ⟨4498039,4726542⟩,
  ⟨4497824,4726337⟩,
  ⟨4497609,4726131⟩,
  ⟨4497394,4725926⟩,
  ⟨4497179,4725721⟩,
  ⟨4496965,4725516⟩,
  ⟨4496750,4725311⟩
]

theorem screenB564600Block01952_01984 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01952 screenB564600Boundary01984 screenB564600Rows01952_01984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 1952 screenB564600Rows01952_01984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows01984_02016 : List CellEndpoint := [
  ⟨4496536,4725106⟩,
  ⟨4496322,4724901⟩,
  ⟨4496107,4724696⟩,
  ⟨4495893,4724492⟩,
  ⟨4495679,4724287⟩,
  ⟨4495465,4724083⟩,
  ⟨4495252,4723879⟩,
  ⟨4495038,4723674⟩,
  ⟨4494824,4723470⟩,
  ⟨4494611,4723266⟩,
  ⟨4494398,4723062⟩,
  ⟨4494184,4722858⟩,
  ⟨4493971,4722655⟩,
  ⟨4493758,4722451⟩,
  ⟨4493545,4722247⟩,
  ⟨4493332,4722044⟩,
  ⟨4493119,4721840⟩,
  ⟨4492906,4721637⟩,
  ⟨4492694,4721434⟩,
  ⟨4492481,4721231⟩,
  ⟨4492269,4721028⟩,
  ⟨4492057,4720825⟩,
  ⟨4491844,4720622⟩,
  ⟨4491632,4720419⟩,
  ⟨4491420,4720217⟩,
  ⟨4491208,4720014⟩,
  ⟨4490996,4719812⟩,
  ⟨4490785,4719609⟩,
  ⟨4490573,4719407⟩,
  ⟨4490361,4719205⟩,
  ⟨4490150,4719003⟩,
  ⟨4489939,4718801⟩
]

theorem screenB564600Block01984_02016 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01984 screenB564600Boundary02016 screenB564600Rows01984_02016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 1984 screenB564600Rows01984_02016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows02016_02048 : List CellEndpoint := [
  ⟨4489727,4718599⟩,
  ⟨4489516,4718397⟩,
  ⟨4489305,4718195⟩,
  ⟨4489094,4717994⟩,
  ⟨4488883,4717792⟩,
  ⟨4488672,4717591⟩,
  ⟨4488462,4717389⟩,
  ⟨4488251,4717188⟩,
  ⟨4488041,4716987⟩,
  ⟨4487830,4716786⟩,
  ⟨4487620,4716585⟩,
  ⟨4487410,4716384⟩,
  ⟨4487200,4716183⟩,
  ⟨4486990,4715983⟩,
  ⟨4486780,4715782⟩,
  ⟨4486570,4715581⟩,
  ⟨4486360,4715381⟩,
  ⟨4486150,4715181⟩,
  ⟨4485941,4714980⟩,
  ⟨4485731,4714780⟩,
  ⟨4485522,4714580⟩,
  ⟨4485313,4714380⟩,
  ⟨4485103,4714180⟩,
  ⟨4484894,4713980⟩,
  ⟨4484685,4713781⟩,
  ⟨4484476,4713581⟩,
  ⟨4484268,4713382⟩,
  ⟨4484059,4713182⟩,
  ⟨4483850,4712983⟩,
  ⟨4483642,4712784⟩,
  ⟨4483433,4712584⟩,
  ⟨4483225,4712385⟩
]

theorem screenB564600Block02016_02048 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02016 screenB564600Boundary02048 screenB564600Rows02016_02048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 2016 screenB564600Rows02016_02048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows01024_01088 : List CellEndpoint := screenB564600Rows01024_01056++screenB564600Rows01056_01088
theorem screenB564600Block01024_01088 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01024 screenB564600Boundary01088 screenB564600Rows01024_01088 :=
  screenB564600Block01024_01056.append screenB564600Block01056_01088

def screenB564600Rows01088_01152 : List CellEndpoint := screenB564600Rows01088_01120++screenB564600Rows01120_01152
theorem screenB564600Block01088_01152 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01088 screenB564600Boundary01152 screenB564600Rows01088_01152 :=
  screenB564600Block01088_01120.append screenB564600Block01120_01152

def screenB564600Rows01024_01152 : List CellEndpoint := screenB564600Rows01024_01088++screenB564600Rows01088_01152
theorem screenB564600Block01024_01152 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01024 screenB564600Boundary01152 screenB564600Rows01024_01152 :=
  screenB564600Block01024_01088.append screenB564600Block01088_01152

def screenB564600Rows01152_01216 : List CellEndpoint := screenB564600Rows01152_01184++screenB564600Rows01184_01216
theorem screenB564600Block01152_01216 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01152 screenB564600Boundary01216 screenB564600Rows01152_01216 :=
  screenB564600Block01152_01184.append screenB564600Block01184_01216

def screenB564600Rows01216_01280 : List CellEndpoint := screenB564600Rows01216_01248++screenB564600Rows01248_01280
theorem screenB564600Block01216_01280 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01216 screenB564600Boundary01280 screenB564600Rows01216_01280 :=
  screenB564600Block01216_01248.append screenB564600Block01248_01280

def screenB564600Rows01152_01280 : List CellEndpoint := screenB564600Rows01152_01216++screenB564600Rows01216_01280
theorem screenB564600Block01152_01280 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01152 screenB564600Boundary01280 screenB564600Rows01152_01280 :=
  screenB564600Block01152_01216.append screenB564600Block01216_01280

def screenB564600Rows01024_01280 : List CellEndpoint := screenB564600Rows01024_01152++screenB564600Rows01152_01280
theorem screenB564600Block01024_01280 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01024 screenB564600Boundary01280 screenB564600Rows01024_01280 :=
  screenB564600Block01024_01152.append screenB564600Block01152_01280

def screenB564600Rows01280_01344 : List CellEndpoint := screenB564600Rows01280_01312++screenB564600Rows01312_01344
theorem screenB564600Block01280_01344 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01280 screenB564600Boundary01344 screenB564600Rows01280_01344 :=
  screenB564600Block01280_01312.append screenB564600Block01312_01344

def screenB564600Rows01344_01408 : List CellEndpoint := screenB564600Rows01344_01376++screenB564600Rows01376_01408
theorem screenB564600Block01344_01408 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01344 screenB564600Boundary01408 screenB564600Rows01344_01408 :=
  screenB564600Block01344_01376.append screenB564600Block01376_01408

def screenB564600Rows01280_01408 : List CellEndpoint := screenB564600Rows01280_01344++screenB564600Rows01344_01408
theorem screenB564600Block01280_01408 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01280 screenB564600Boundary01408 screenB564600Rows01280_01408 :=
  screenB564600Block01280_01344.append screenB564600Block01344_01408

def screenB564600Rows01408_01472 : List CellEndpoint := screenB564600Rows01408_01440++screenB564600Rows01440_01472
theorem screenB564600Block01408_01472 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01408 screenB564600Boundary01472 screenB564600Rows01408_01472 :=
  screenB564600Block01408_01440.append screenB564600Block01440_01472

def screenB564600Rows01472_01536 : List CellEndpoint := screenB564600Rows01472_01504++screenB564600Rows01504_01536
theorem screenB564600Block01472_01536 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01472 screenB564600Boundary01536 screenB564600Rows01472_01536 :=
  screenB564600Block01472_01504.append screenB564600Block01504_01536

def screenB564600Rows01408_01536 : List CellEndpoint := screenB564600Rows01408_01472++screenB564600Rows01472_01536
theorem screenB564600Block01408_01536 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01408 screenB564600Boundary01536 screenB564600Rows01408_01536 :=
  screenB564600Block01408_01472.append screenB564600Block01472_01536

def screenB564600Rows01280_01536 : List CellEndpoint := screenB564600Rows01280_01408++screenB564600Rows01408_01536
theorem screenB564600Block01280_01536 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01280 screenB564600Boundary01536 screenB564600Rows01280_01536 :=
  screenB564600Block01280_01408.append screenB564600Block01408_01536

def screenB564600Rows01024_01536 : List CellEndpoint := screenB564600Rows01024_01280++screenB564600Rows01280_01536
theorem screenB564600Block01024_01536 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01024 screenB564600Boundary01536 screenB564600Rows01024_01536 :=
  screenB564600Block01024_01280.append screenB564600Block01280_01536

def screenB564600Rows01536_01600 : List CellEndpoint := screenB564600Rows01536_01568++screenB564600Rows01568_01600
theorem screenB564600Block01536_01600 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01536 screenB564600Boundary01600 screenB564600Rows01536_01600 :=
  screenB564600Block01536_01568.append screenB564600Block01568_01600

def screenB564600Rows01600_01664 : List CellEndpoint := screenB564600Rows01600_01632++screenB564600Rows01632_01664
theorem screenB564600Block01600_01664 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01600 screenB564600Boundary01664 screenB564600Rows01600_01664 :=
  screenB564600Block01600_01632.append screenB564600Block01632_01664

def screenB564600Rows01536_01664 : List CellEndpoint := screenB564600Rows01536_01600++screenB564600Rows01600_01664
theorem screenB564600Block01536_01664 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01536 screenB564600Boundary01664 screenB564600Rows01536_01664 :=
  screenB564600Block01536_01600.append screenB564600Block01600_01664

def screenB564600Rows01664_01728 : List CellEndpoint := screenB564600Rows01664_01696++screenB564600Rows01696_01728
theorem screenB564600Block01664_01728 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01664 screenB564600Boundary01728 screenB564600Rows01664_01728 :=
  screenB564600Block01664_01696.append screenB564600Block01696_01728

def screenB564600Rows01728_01792 : List CellEndpoint := screenB564600Rows01728_01760++screenB564600Rows01760_01792
theorem screenB564600Block01728_01792 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01728 screenB564600Boundary01792 screenB564600Rows01728_01792 :=
  screenB564600Block01728_01760.append screenB564600Block01760_01792

def screenB564600Rows01664_01792 : List CellEndpoint := screenB564600Rows01664_01728++screenB564600Rows01728_01792
theorem screenB564600Block01664_01792 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01664 screenB564600Boundary01792 screenB564600Rows01664_01792 :=
  screenB564600Block01664_01728.append screenB564600Block01728_01792

def screenB564600Rows01536_01792 : List CellEndpoint := screenB564600Rows01536_01664++screenB564600Rows01664_01792
theorem screenB564600Block01536_01792 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01536 screenB564600Boundary01792 screenB564600Rows01536_01792 :=
  screenB564600Block01536_01664.append screenB564600Block01664_01792

def screenB564600Rows01792_01856 : List CellEndpoint := screenB564600Rows01792_01824++screenB564600Rows01824_01856
theorem screenB564600Block01792_01856 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01792 screenB564600Boundary01856 screenB564600Rows01792_01856 :=
  screenB564600Block01792_01824.append screenB564600Block01824_01856

def screenB564600Rows01856_01920 : List CellEndpoint := screenB564600Rows01856_01888++screenB564600Rows01888_01920
theorem screenB564600Block01856_01920 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01856 screenB564600Boundary01920 screenB564600Rows01856_01920 :=
  screenB564600Block01856_01888.append screenB564600Block01888_01920

def screenB564600Rows01792_01920 : List CellEndpoint := screenB564600Rows01792_01856++screenB564600Rows01856_01920
theorem screenB564600Block01792_01920 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01792 screenB564600Boundary01920 screenB564600Rows01792_01920 :=
  screenB564600Block01792_01856.append screenB564600Block01856_01920

def screenB564600Rows01920_01984 : List CellEndpoint := screenB564600Rows01920_01952++screenB564600Rows01952_01984
theorem screenB564600Block01920_01984 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01920 screenB564600Boundary01984 screenB564600Rows01920_01984 :=
  screenB564600Block01920_01952.append screenB564600Block01952_01984

def screenB564600Rows01984_02048 : List CellEndpoint := screenB564600Rows01984_02016++screenB564600Rows02016_02048
theorem screenB564600Block01984_02048 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01984 screenB564600Boundary02048 screenB564600Rows01984_02048 :=
  screenB564600Block01984_02016.append screenB564600Block02016_02048

def screenB564600Rows01920_02048 : List CellEndpoint := screenB564600Rows01920_01984++screenB564600Rows01984_02048
theorem screenB564600Block01920_02048 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01920 screenB564600Boundary02048 screenB564600Rows01920_02048 :=
  screenB564600Block01920_01984.append screenB564600Block01984_02048

def screenB564600Rows01792_02048 : List CellEndpoint := screenB564600Rows01792_01920++screenB564600Rows01920_02048
theorem screenB564600Block01792_02048 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01792 screenB564600Boundary02048 screenB564600Rows01792_02048 :=
  screenB564600Block01792_01920.append screenB564600Block01920_02048

def screenB564600Rows01536_02048 : List CellEndpoint := screenB564600Rows01536_01792++screenB564600Rows01792_02048
theorem screenB564600Block01536_02048 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01536 screenB564600Boundary02048 screenB564600Rows01536_02048 :=
  screenB564600Block01536_01792.append screenB564600Block01792_02048

def screenB564600Rows01024_02048 : List CellEndpoint := screenB564600Rows01024_01536++screenB564600Rows01536_02048
theorem screenB564600Block01024_02048 : GridCertificateBlock screenB564600Parameters screenB564600Boundary01024 screenB564600Boundary02048 screenB564600Rows01024_02048 :=
  screenB564600Block01024_01536.append screenB564600Block01536_02048

end V8.RealModel.ScreenGrid
