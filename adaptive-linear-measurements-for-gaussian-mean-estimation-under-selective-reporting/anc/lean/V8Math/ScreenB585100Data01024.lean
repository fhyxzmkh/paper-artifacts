import V8Math.ScreenB585100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB585100Rows01024_01056 : List CellEndpoint := [
  ⟨4777338,4994155⟩,
  ⟨4776945,4993779⟩,
  ⟨4776553,4993402⟩,
  ⟨4776162,4993026⟩,
  ⟨4775770,4992650⟩,
  ⟨4775379,4992275⟩,
  ⟨4774989,4991900⟩,
  ⟨4774599,4991525⟩,
  ⟨4774209,4991150⟩,
  ⟨4773819,4990776⟩,
  ⟨4773430,4990402⟩,
  ⟨4773041,4990029⟩,
  ⟨4772653,4989656⟩,
  ⟨4772265,4989283⟩,
  ⟨4771877,4988911⟩,
  ⟨4771490,4988539⟩,
  ⟨4771102,4988167⟩,
  ⟨4770716,4987795⟩,
  ⟨4770329,4987424⟩,
  ⟨4769943,4987053⟩,
  ⟨4769557,4986683⟩,
  ⟨4769172,4986313⟩,
  ⟨4768787,4985943⟩,
  ⟨4768402,4985574⟩,
  ⟨4768018,4985205⟩,
  ⟨4767634,4984836⟩,
  ⟨4767250,4984467⟩,
  ⟨4766867,4984099⟩,
  ⟨4766484,4983731⟩,
  ⟨4766101,4983364⟩,
  ⟨4765719,4982997⟩,
  ⟨4765337,4982630⟩
]

theorem screenB585100Block01024_01056 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01024 screenB585100Boundary01056 screenB585100Rows01024_01056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 1024 screenB585100Rows01024_01056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows01056_01088 : List CellEndpoint := [
  ⟨4764955,4982263⟩,
  ⟨4764574,4981897⟩,
  ⟨4764193,4981531⟩,
  ⟨4763812,4981165⟩,
  ⟨4763432,4980800⟩,
  ⟨4763052,4980435⟩,
  ⟨4762672,4980071⟩,
  ⟨4762293,4979706⟩,
  ⟨4761913,4979342⟩,
  ⟨4761535,4978979⟩,
  ⟨4761156,4978615⟩,
  ⟨4760778,4978252⟩,
  ⟨4760401,4977890⟩,
  ⟨4760023,4977527⟩,
  ⟨4759646,4977165⟩,
  ⟨4759269,4976803⟩,
  ⟨4758893,4976442⟩,
  ⟨4758517,4976081⟩,
  ⟨4758141,4975720⟩,
  ⟨4757765,4975359⟩,
  ⟨4757390,4974999⟩,
  ⟨4757016,4974639⟩,
  ⟨4756641,4974280⟩,
  ⟨4756267,4973920⟩,
  ⟨4755893,4973561⟩,
  ⟨4755519,4973203⟩,
  ⟨4755146,4972844⟩,
  ⟨4754773,4972486⟩,
  ⟨4754401,4972129⟩,
  ⟨4754028,4971771⟩,
  ⟨4753656,4971414⟩,
  ⟨4753285,4971057⟩
]

theorem screenB585100Block01056_01088 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01056 screenB585100Boundary01088 screenB585100Rows01056_01088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 1056 screenB585100Rows01056_01088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows01088_01120 : List CellEndpoint := [
  ⟨4752913,4970701⟩,
  ⟨4752542,4970344⟩,
  ⟨4752172,4969989⟩,
  ⟨4751801,4969633⟩,
  ⟨4751431,4969278⟩,
  ⟨4751061,4968923⟩,
  ⟨4750692,4968568⟩,
  ⟨4750323,4968213⟩,
  ⟨4749954,4967859⟩,
  ⟨4749585,4967506⟩,
  ⟨4749217,4967152⟩,
  ⟨4748849,4966799⟩,
  ⟨4748482,4966446⟩,
  ⟨4748114,4966093⟩,
  ⟨4747747,4965741⟩,
  ⟨4747381,4965389⟩,
  ⟨4747014,4965037⟩,
  ⟨4746648,4964686⟩,
  ⟨4746282,4964335⟩,
  ⟨4745917,4963984⟩,
  ⟨4745552,4963633⟩,
  ⟨4745187,4963283⟩,
  ⟨4744822,4962933⟩,
  ⟨4744458,4962583⟩,
  ⟨4744094,4962234⟩,
  ⟨4743731,4961885⟩,
  ⟨4743367,4961536⟩,
  ⟨4743004,4961188⟩,
  ⟨4742641,4960839⟩,
  ⟨4742279,4960491⟩,
  ⟨4741917,4960144⟩,
  ⟨4741555,4959796⟩
]

theorem screenB585100Block01088_01120 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01088 screenB585100Boundary01120 screenB585100Rows01088_01120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 1088 screenB585100Rows01088_01120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows01120_01152 : List CellEndpoint := [
  ⟨4741193,4959449⟩,
  ⟨4740832,4959103⟩,
  ⟨4740471,4958756⟩,
  ⟨4740110,4958410⟩,
  ⟨4739750,4958064⟩,
  ⟨4739390,4957718⟩,
  ⟨4739030,4957373⟩,
  ⟨4738671,4957028⟩,
  ⟨4738312,4956683⟩,
  ⟨4737953,4956339⟩,
  ⟨4737594,4955994⟩,
  ⟨4737236,4955650⟩,
  ⟨4736878,4955307⟩,
  ⟨4736520,4954963⟩,
  ⟨4736162,4954620⟩,
  ⟨4735805,4954277⟩,
  ⟨4735448,4953935⟩,
  ⟨4735092,4953593⟩,
  ⟨4734736,4953251⟩,
  ⟨4734380,4952909⟩,
  ⟨4734024,4952568⟩,
  ⟨4733668,4952226⟩,
  ⟨4733313,4951886⟩,
  ⟨4732958,4951545⟩,
  ⟨4732604,4951205⟩,
  ⟨4732250,4950865⟩,
  ⟨4731896,4950525⟩,
  ⟨4731542,4950185⟩,
  ⟨4731188,4949846⟩,
  ⟨4730835,4949507⟩,
  ⟨4730482,4949169⟩,
  ⟨4730130,4948830⟩
]

theorem screenB585100Block01120_01152 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01120 screenB585100Boundary01152 screenB585100Rows01120_01152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 1120 screenB585100Rows01120_01152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows01152_01184 : List CellEndpoint := [
  ⟨4729777,4948492⟩,
  ⟨4729425,4948154⟩,
  ⟨4729074,4947817⟩,
  ⟨4728722,4947479⟩,
  ⟨4728371,4947142⟩,
  ⟨4728020,4946806⟩,
  ⟨4727670,4946469⟩,
  ⟨4727319,4946133⟩,
  ⟨4726969,4945797⟩,
  ⟨4726619,4945461⟩,
  ⟨4726270,4945126⟩,
  ⟨4725921,4944791⟩,
  ⟨4725572,4944456⟩,
  ⟨4725223,4944121⟩,
  ⟨4724874,4943787⟩,
  ⟨4724526,4943453⟩,
  ⟨4724178,4943119⟩,
  ⟨4723831,4942785⟩,
  ⟨4723484,4942452⟩,
  ⟨4723137,4942119⟩,
  ⟨4722790,4941786⟩,
  ⟨4722443,4941454⟩,
  ⟨4722097,4941122⟩,
  ⟨4721751,4940790⟩,
  ⟨4721405,4940458⟩,
  ⟨4721060,4940126⟩,
  ⟨4720715,4939795⟩,
  ⟨4720370,4939464⟩,
  ⟨4720025,4939134⟩,
  ⟨4719681,4938803⟩,
  ⟨4719337,4938473⟩,
  ⟨4718993,4938143⟩
]

theorem screenB585100Block01152_01184 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01152 screenB585100Boundary01184 screenB585100Rows01152_01184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 1152 screenB585100Rows01152_01184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows01184_01216 : List CellEndpoint := [
  ⟨4718650,4937813⟩,
  ⟨4718306,4937484⟩,
  ⟨4717963,4937155⟩,
  ⟨4717621,4936826⟩,
  ⟨4717278,4936497⟩,
  ⟨4716936,4936169⟩,
  ⟨4716594,4935841⟩,
  ⟨4716252,4935513⟩,
  ⟨4715911,4935186⟩,
  ⟨4715570,4934858⟩,
  ⟨4715229,4934531⟩,
  ⟨4714888,4934204⟩,
  ⟨4714548,4933878⟩,
  ⟨4714208,4933551⟩,
  ⟨4713868,4933225⟩,
  ⟨4713528,4932900⟩,
  ⟨4713189,4932574⟩,
  ⟨4712850,4932249⟩,
  ⟨4712511,4931924⟩,
  ⟨4712173,4931599⟩,
  ⟨4711834,4931274⟩,
  ⟨4711496,4930950⟩,
  ⟨4711158,4930626⟩,
  ⟨4710821,4930302⟩,
  ⟨4710484,4929979⟩,
  ⟨4710147,4929655⟩,
  ⟨4709810,4929332⟩,
  ⟨4709473,4929009⟩,
  ⟨4709137,4928687⟩,
  ⟨4708801,4928364⟩,
  ⟨4708466,4928042⟩,
  ⟨4708130,4927720⟩
]

theorem screenB585100Block01184_01216 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01184 screenB585100Boundary01216 screenB585100Rows01184_01216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 1184 screenB585100Rows01184_01216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows01216_01248 : List CellEndpoint := [
  ⟨4707795,4927399⟩,
  ⟨4707460,4927078⟩,
  ⟨4707125,4926756⟩,
  ⟨4706791,4926436⟩,
  ⟨4706457,4926115⟩,
  ⟨4706123,4925795⟩,
  ⟨4705789,4925474⟩,
  ⟨4705455,4925155⟩,
  ⟨4705122,4924835⟩,
  ⟨4704789,4924516⟩,
  ⟨4704457,4924196⟩,
  ⟨4704124,4923877⟩,
  ⟨4703792,4923559⟩,
  ⟨4703460,4923240⟩,
  ⟨4703128,4922922⟩,
  ⟨4702797,4922604⟩,
  ⟨4702466,4922286⟩,
  ⟨4702135,4921969⟩,
  ⟨4701804,4921652⟩,
  ⟨4701473,4921335⟩,
  ⟨4701143,4921018⟩,
  ⟨4700813,4920701⟩,
  ⟨4700484,4920385⟩,
  ⟨4700154,4920069⟩,
  ⟨4699825,4919753⟩,
  ⟨4699496,4919438⟩,
  ⟨4699167,4919122⟩,
  ⟨4698838,4918807⟩,
  ⟨4698510,4918492⟩,
  ⟨4698182,4918178⟩,
  ⟨4697854,4917863⟩,
  ⟨4697527,4917549⟩
]

theorem screenB585100Block01216_01248 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01216 screenB585100Boundary01248 screenB585100Rows01216_01248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 1216 screenB585100Rows01216_01248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows01248_01280 : List CellEndpoint := [
  ⟨4697200,4917235⟩,
  ⟨4696872,4916921⟩,
  ⟨4696546,4916608⟩,
  ⟨4696219,4916295⟩,
  ⟨4695893,4915982⟩,
  ⟨4695567,4915669⟩,
  ⟨4695241,4915356⟩,
  ⟨4694915,4915044⟩,
  ⟨4694590,4914732⟩,
  ⟨4694265,4914420⟩,
  ⟨4693940,4914108⟩,
  ⟨4693615,4913797⟩,
  ⟨4693291,4913486⟩,
  ⟨4692966,4913175⟩,
  ⟨4692642,4912864⟩,
  ⟨4692319,4912554⟩,
  ⟨4691995,4912243⟩,
  ⟨4691672,4911933⟩,
  ⟨4691349,4911624⟩,
  ⟨4691026,4911314⟩,
  ⟨4690704,4911005⟩,
  ⟨4690381,4910695⟩,
  ⟨4690059,4910387⟩,
  ⟨4689737,4910078⟩,
  ⟨4689416,4909769⟩,
  ⟨4689094,4909461⟩,
  ⟨4688773,4909153⟩,
  ⟨4688452,4908845⟩,
  ⟨4688131,4908538⟩,
  ⟨4687811,4908231⟩,
  ⟨4687491,4907923⟩,
  ⟨4687171,4907617⟩
]

theorem screenB585100Block01248_01280 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01248 screenB585100Boundary01280 screenB585100Rows01248_01280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 1248 screenB585100Rows01248_01280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows01280_01312 : List CellEndpoint := [
  ⟨4686851,4907310⟩,
  ⟨4686531,4907003⟩,
  ⟨4686212,4906697⟩,
  ⟨4685893,4906391⟩,
  ⟨4685574,4906085⟩,
  ⟨4685256,4905780⟩,
  ⟨4684937,4905474⟩,
  ⟨4684619,4905169⟩,
  ⟨4684301,4904864⟩,
  ⟨4683983,4904560⟩,
  ⟨4683666,4904255⟩,
  ⟨4683349,4903951⟩,
  ⟨4683031,4903647⟩,
  ⟨4682715,4903343⟩,
  ⟨4682398,4903040⟩,
  ⟨4682082,4902736⟩,
  ⟨4681766,4902433⟩,
  ⟨4681450,4902130⟩,
  ⟨4681134,4901827⟩,
  ⟨4680818,4901525⟩,
  ⟨4680503,4901223⟩,
  ⟨4680188,4900920⟩,
  ⟨4679873,4900619⟩,
  ⟨4679559,4900317⟩,
  ⟨4679244,4900015⟩,
  ⟨4678930,4899714⟩,
  ⟨4678616,4899413⟩,
  ⟨4678303,4899112⟩,
  ⟨4677989,4898812⟩,
  ⟨4677676,4898511⟩,
  ⟨4677363,4898211⟩,
  ⟨4677050,4897911⟩
]

theorem screenB585100Block01280_01312 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01280 screenB585100Boundary01312 screenB585100Rows01280_01312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 1280 screenB585100Rows01280_01312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows01312_01344 : List CellEndpoint := [
  ⟨4676737,4897612⟩,
  ⟨4676425,4897312⟩,
  ⟨4676113,4897013⟩,
  ⟨4675801,4896714⟩,
  ⟨4675489,4896415⟩,
  ⟨4675178,4896116⟩,
  ⟨4674866,4895818⟩,
  ⟨4674555,4895519⟩,
  ⟨4674244,4895221⟩,
  ⟨4673934,4894923⟩,
  ⟨4673623,4894626⟩,
  ⟨4673313,4894328⟩,
  ⟨4673003,4894031⟩,
  ⟨4672693,4893734⟩,
  ⟨4672384,4893437⟩,
  ⟨4672074,4893141⟩,
  ⟨4671765,4892844⟩,
  ⟨4671456,4892548⟩,
  ⟨4671148,4892252⟩,
  ⟨4670839,4891956⟩,
  ⟨4670531,4891661⟩,
  ⟨4670223,4891365⟩,
  ⟨4669915,4891070⟩,
  ⟨4669607,4890775⟩,
  ⟨4669300,4890481⟩,
  ⟨4668993,4890186⟩,
  ⟨4668686,4889892⟩,
  ⟨4668379,4889598⟩,
  ⟨4668072,4889304⟩,
  ⟨4667766,4889010⟩,
  ⟨4667460,4888716⟩,
  ⟨4667154,4888423⟩
]

theorem screenB585100Block01312_01344 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01312 screenB585100Boundary01344 screenB585100Rows01312_01344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 1312 screenB585100Rows01312_01344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows01344_01376 : List CellEndpoint := [
  ⟨4666848,4888130⟩,
  ⟨4666542,4887837⟩,
  ⟨4666237,4887544⟩,
  ⟨4665932,4887252⟩,
  ⟨4665627,4886959⟩,
  ⟨4665322,4886667⟩,
  ⟨4665018,4886375⟩,
  ⟨4664713,4886084⟩,
  ⟨4664409,4885792⟩,
  ⟨4664105,4885501⟩,
  ⟨4663802,4885210⟩,
  ⟨4663498,4884919⟩,
  ⟨4663195,4884628⟩,
  ⟨4662892,4884337⟩,
  ⟨4662589,4884047⟩,
  ⟨4662286,4883757⟩,
  ⟨4661984,4883467⟩,
  ⟨4661682,4883177⟩,
  ⟨4661379,4882888⟩,
  ⟨4661078,4882598⟩,
  ⟨4660776,4882309⟩,
  ⟨4660475,4882020⟩,
  ⟨4660173,4881732⟩,
  ⟨4659872,4881443⟩,
  ⟨4659571,4881155⟩,
  ⟨4659271,4880867⟩,
  ⟨4658970,4880579⟩,
  ⟨4658670,4880291⟩,
  ⟨4658370,4880003⟩,
  ⟨4658070,4879716⟩,
  ⟨4657771,4879429⟩,
  ⟨4657471,4879142⟩
]

theorem screenB585100Block01344_01376 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01344 screenB585100Boundary01376 screenB585100Rows01344_01376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 1344 screenB585100Rows01344_01376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows01376_01408 : List CellEndpoint := [
  ⟨4657172,4878855⟩,
  ⟨4656873,4878568⟩,
  ⟨4656574,4878282⟩,
  ⟨4656276,4877995⟩,
  ⟨4655977,4877709⟩,
  ⟨4655679,4877424⟩,
  ⟨4655381,4877138⟩,
  ⟨4655083,4876852⟩,
  ⟨4654785,4876567⟩,
  ⟨4654488,4876282⟩,
  ⟨4654191,4875997⟩,
  ⟨4653894,4875712⟩,
  ⟨4653597,4875428⟩,
  ⟨4653300,4875144⟩,
  ⟨4653004,4874859⟩,
  ⟨4652707,4874576⟩,
  ⟨4652411,4874292⟩,
  ⟨4652115,4874008⟩,
  ⟨4651820,4873725⟩,
  ⟨4651524,4873442⟩,
  ⟨4651229,4873159⟩,
  ⟨4650934,4872876⟩,
  ⟨4650639,4872593⟩,
  ⟨4650344,4872311⟩,
  ⟨4650050,4872028⟩,
  ⟨4649755,4871746⟩,
  ⟨4649461,4871464⟩,
  ⟨4649167,4871183⟩,
  ⟨4648874,4870901⟩,
  ⟨4648580,4870620⟩,
  ⟨4648287,4870339⟩,
  ⟨4647994,4870058⟩
]

theorem screenB585100Block01376_01408 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01376 screenB585100Boundary01408 screenB585100Rows01376_01408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 1376 screenB585100Rows01376_01408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows01408_01440 : List CellEndpoint := [
  ⟨4647701,4869777⟩,
  ⟨4647408,4869496⟩,
  ⟨4647115,4869216⟩,
  ⟨4646823,4868936⟩,
  ⟨4646531,4868656⟩,
  ⟨4646239,4868376⟩,
  ⟨4645947,4868096⟩,
  ⟨4645655,4867817⟩,
  ⟨4645364,4867537⟩,
  ⟨4645072,4867258⟩,
  ⟨4644781,4866979⟩,
  ⟨4644490,4866701⟩,
  ⟨4644200,4866422⟩,
  ⟨4643909,4866144⟩,
  ⟨4643619,4865865⟩,
  ⟨4643329,4865587⟩,
  ⟨4643039,4865309⟩,
  ⟨4642749,4865032⟩,
  ⟨4642459,4864754⟩,
  ⟨4642170,4864477⟩,
  ⟨4641881,4864200⟩,
  ⟨4641592,4863923⟩,
  ⟨4641303,4863646⟩,
  ⟨4641014,4863369⟩,
  ⟨4640726,4863093⟩,
  ⟨4640437,4862817⟩,
  ⟨4640149,4862541⟩,
  ⟨4639861,4862265⟩,
  ⟨4639574,4861989⟩,
  ⟨4639286,4861714⟩,
  ⟨4638999,4861438⟩,
  ⟨4638712,4861163⟩
]

theorem screenB585100Block01408_01440 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01408 screenB585100Boundary01440 screenB585100Rows01408_01440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 1408 screenB585100Rows01408_01440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows01440_01472 : List CellEndpoint := [
  ⟨4638425,4860888⟩,
  ⟨4638138,4860613⟩,
  ⟨4637851,4860339⟩,
  ⟨4637565,4860064⟩,
  ⟨4637278,4859790⟩,
  ⟨4636992,4859516⟩,
  ⟨4636706,4859242⟩,
  ⟨4636421,4858968⟩,
  ⟨4636135,4858694⟩,
  ⟨4635850,4858421⟩,
  ⟨4635565,4858148⟩,
  ⟨4635280,4857875⟩,
  ⟨4634995,4857602⟩,
  ⟨4634710,4857329⟩,
  ⟨4634426,4857056⟩,
  ⟨4634141,4856784⟩,
  ⟨4633857,4856512⟩,
  ⟨4633573,4856240⟩,
  ⟨4633290,4855968⟩,
  ⟨4633006,4855696⟩,
  ⟨4632723,4855425⟩,
  ⟨4632439,4855153⟩,
  ⟨4632156,4854882⟩,
  ⟨4631873,4854611⟩,
  ⟨4631591,4854340⟩,
  ⟨4631308,4854070⟩,
  ⟨4631026,4853799⟩,
  ⟨4630744,4853529⟩,
  ⟨4630462,4853259⟩,
  ⟨4630180,4852989⟩,
  ⟨4629898,4852719⟩,
  ⟨4629617,4852449⟩
]

theorem screenB585100Block01440_01472 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01440 screenB585100Boundary01472 screenB585100Rows01440_01472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 1440 screenB585100Rows01440_01472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows01472_01504 : List CellEndpoint := [
  ⟨4629336,4852180⟩,
  ⟨4629055,4851910⟩,
  ⟨4628774,4851641⟩,
  ⟨4628493,4851372⟩,
  ⟨4628212,4851104⟩,
  ⟨4627932,4850835⟩,
  ⟨4627652,4850566⟩,
  ⟨4627372,4850298⟩,
  ⟨4627092,4850030⟩,
  ⟨4626812,4849762⟩,
  ⟨4626533,4849494⟩,
  ⟨4626253,4849227⟩,
  ⟨4625974,4848959⟩,
  ⟨4625695,4848692⟩,
  ⟨4625416,4848425⟩,
  ⟨4625137,4848158⟩,
  ⟨4624859,4847891⟩,
  ⟨4624581,4847624⟩,
  ⟨4624302,4847358⟩,
  ⟨4624025,4847092⟩,
  ⟨4623747,4846826⟩,
  ⟨4623469,4846560⟩,
  ⟨4623192,4846294⟩,
  ⟨4622914,4846028⟩,
  ⟨4622637,4845763⟩,
  ⟨4622360,4845497⟩,
  ⟨4622083,4845232⟩,
  ⟨4621807,4844967⟩,
  ⟨4621530,4844702⟩,
  ⟨4621254,4844438⟩,
  ⟨4620978,4844173⟩,
  ⟨4620702,4843909⟩
]

theorem screenB585100Block01472_01504 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01472 screenB585100Boundary01504 screenB585100Rows01472_01504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 1472 screenB585100Rows01472_01504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows01504_01536 : List CellEndpoint := [
  ⟨4620426,4843645⟩,
  ⟨4620151,4843381⟩,
  ⟨4619875,4843117⟩,
  ⟨4619600,4842853⟩,
  ⟨4619325,4842590⟩,
  ⟨4619050,4842326⟩,
  ⟨4618775,4842063⟩,
  ⟨4618500,4841800⟩,
  ⟨4618226,4841537⟩,
  ⟨4617952,4841274⟩,
  ⟨4617678,4841012⟩,
  ⟨4617404,4840750⟩,
  ⟨4617130,4840487⟩,
  ⟨4616856,4840225⟩,
  ⟨4616583,4839963⟩,
  ⟨4616310,4839702⟩,
  ⟨4616036,4839440⟩,
  ⟨4615763,4839179⟩,
  ⟨4615491,4838917⟩,
  ⟨4615218,4838656⟩,
  ⟨4614946,4838395⟩,
  ⟨4614673,4838134⟩,
  ⟨4614401,4837874⟩,
  ⟨4614129,4837613⟩,
  ⟨4613857,4837353⟩,
  ⟨4613586,4837093⟩,
  ⟨4613314,4836833⟩,
  ⟨4613043,4836573⟩,
  ⟨4612772,4836313⟩,
  ⟨4612501,4836054⟩,
  ⟨4612230,4835794⟩,
  ⟨4611959,4835535⟩
]

theorem screenB585100Block01504_01536 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01504 screenB585100Boundary01536 screenB585100Rows01504_01536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 1504 screenB585100Rows01504_01536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows01536_01568 : List CellEndpoint := [
  ⟨4611689,4835276⟩,
  ⟨4611418,4835017⟩,
  ⟨4611148,4834758⟩,
  ⟨4610878,4834500⟩,
  ⟨4610608,4834241⟩,
  ⟨4610339,4833983⟩,
  ⟨4610069,4833725⟩,
  ⟨4609800,4833467⟩,
  ⟨4609530,4833209⟩,
  ⟨4609261,4832951⟩,
  ⟨4608993,4832694⟩,
  ⟨4608724,4832436⟩,
  ⟨4608455,4832179⟩,
  ⟨4608187,4831922⟩,
  ⟨4607918,4831665⟩,
  ⟨4607650,4831408⟩,
  ⟨4607382,4831152⟩,
  ⟨4607115,4830895⟩,
  ⟨4606847,4830639⟩,
  ⟨4606580,4830383⟩,
  ⟨4606312,4830127⟩,
  ⟨4606045,4829871⟩,
  ⟨4605778,4829615⟩,
  ⟨4605511,4829360⟩,
  ⟨4605244,4829104⟩,
  ⟨4604978,4828849⟩,
  ⟨4604712,4828594⟩,
  ⟨4604445,4828339⟩,
  ⟨4604179,4828084⟩,
  ⟨4603913,4827830⟩,
  ⟨4603648,4827575⟩,
  ⟨4603382,4827321⟩
]

theorem screenB585100Block01536_01568 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01536 screenB585100Boundary01568 screenB585100Rows01536_01568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 1536 screenB585100Rows01536_01568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows01568_01600 : List CellEndpoint := [
  ⟨4603117,4827066⟩,
  ⟨4602851,4826812⟩,
  ⟨4602586,4826559⟩,
  ⟨4602321,4826305⟩,
  ⟨4602056,4826051⟩,
  ⟨4601792,4825798⟩,
  ⟨4601527,4825544⟩,
  ⟨4601263,4825291⟩,
  ⟨4600999,4825038⟩,
  ⟨4600734,4824785⟩,
  ⟨4600471,4824533⟩,
  ⟨4600207,4824280⟩,
  ⟨4599943,4824028⟩,
  ⟨4599680,4823776⟩,
  ⟨4599417,4823523⟩,
  ⟨4599153,4823271⟩,
  ⟨4598890,4823020⟩,
  ⟨4598628,4822768⟩,
  ⟨4598365,4822516⟩,
  ⟨4598102,4822265⟩,
  ⟨4597840,4822014⟩,
  ⟨4597578,4821763⟩,
  ⟨4597316,4821512⟩,
  ⟨4597054,4821261⟩,
  ⟨4596792,4821010⟩,
  ⟨4596530,4820760⟩,
  ⟨4596269,4820509⟩,
  ⟨4596008,4820259⟩,
  ⟨4595746,4820009⟩,
  ⟨4595485,4819759⟩,
  ⟨4595224,4819509⟩,
  ⟨4594964,4819260⟩
]

theorem screenB585100Block01568_01600 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01568 screenB585100Boundary01600 screenB585100Rows01568_01600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 1568 screenB585100Rows01568_01600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows01600_01632 : List CellEndpoint := [
  ⟨4594703,4819010⟩,
  ⟨4594443,4818761⟩,
  ⟨4594182,4818512⟩,
  ⟨4593922,4818263⟩,
  ⟨4593662,4818014⟩,
  ⟨4593402,4817765⟩,
  ⟨4593143,4817516⟩,
  ⟨4592883,4817268⟩,
  ⟨4592624,4817020⟩,
  ⟨4592365,4816771⟩,
  ⟨4592106,4816523⟩,
  ⟨4591847,4816275⟩,
  ⟨4591588,4816028⟩,
  ⟨4591329,4815780⟩,
  ⟨4591071,4815533⟩,
  ⟨4590812,4815285⟩,
  ⟨4590554,4815038⟩,
  ⟨4590296,4814791⟩,
  ⟨4590038,4814544⟩,
  ⟨4589780,4814297⟩,
  ⟨4589523,4814051⟩,
  ⟨4589265,4813804⟩,
  ⟨4589008,4813558⟩,
  ⟨4588751,4813311⟩,
  ⟨4588494,4813065⟩,
  ⟨4588237,4812819⟩,
  ⟨4587980,4812574⟩,
  ⟨4587723,4812328⟩,
  ⟨4587467,4812082⟩,
  ⟨4587211,4811837⟩,
  ⟨4586954,4811592⟩,
  ⟨4586698,4811347⟩
]

theorem screenB585100Block01600_01632 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01600 screenB585100Boundary01632 screenB585100Rows01600_01632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 1600 screenB585100Rows01600_01632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows01632_01664 : List CellEndpoint := [
  ⟨4586442,4811102⟩,
  ⟨4586187,4810857⟩,
  ⟨4585931,4810612⟩,
  ⟨4585676,4810368⟩,
  ⟨4585420,4810123⟩,
  ⟨4585165,4809879⟩,
  ⟨4584910,4809635⟩,
  ⟨4584655,4809391⟩,
  ⟨4584400,4809147⟩,
  ⟨4584146,4808903⟩,
  ⟨4583891,4808660⟩,
  ⟨4583637,4808416⟩,
  ⟨4583383,4808173⟩,
  ⟨4583129,4807930⟩,
  ⟨4582875,4807687⟩,
  ⟨4582621,4807444⟩,
  ⟨4582367,4807201⟩,
  ⟨4582114,4806958⟩,
  ⟨4581861,4806716⟩,
  ⟨4581607,4806473⟩,
  ⟨4581354,4806231⟩,
  ⟨4581102,4805989⟩,
  ⟨4580849,4805747⟩,
  ⟨4580596,4805505⟩,
  ⟨4580344,4805263⟩,
  ⟨4580091,4805022⟩,
  ⟨4579839,4804781⟩,
  ⟨4579587,4804539⟩,
  ⟨4579335,4804298⟩,
  ⟨4579083,4804057⟩,
  ⟨4578832,4803816⟩,
  ⟨4578580,4803575⟩
]

theorem screenB585100Block01632_01664 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01632 screenB585100Boundary01664 screenB585100Rows01632_01664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 1632 screenB585100Rows01632_01664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows01664_01696 : List CellEndpoint := [
  ⟨4578329,4803335⟩,
  ⟨4578077,4803094⟩,
  ⟨4577826,4802854⟩,
  ⟨4577575,4802614⟩,
  ⟨4577324,4802374⟩,
  ⟨4577074,4802134⟩,
  ⟨4576823,4801894⟩,
  ⟨4576573,4801654⟩,
  ⟨4576323,4801415⟩,
  ⟨4576072,4801175⟩,
  ⟨4575822,4800936⟩,
  ⟨4575572,4800697⟩,
  ⟨4575323,4800458⟩,
  ⟨4575073,4800219⟩,
  ⟨4574824,4799980⟩,
  ⟨4574574,4799741⟩,
  ⟨4574325,4799503⟩,
  ⟨4574076,4799265⟩,
  ⟨4573827,4799026⟩,
  ⟨4573578,4798788⟩,
  ⟨4573330,4798550⟩,
  ⟨4573081,4798312⟩,
  ⟨4572833,4798075⟩,
  ⟨4572585,4797837⟩,
  ⟨4572337,4797600⟩,
  ⟨4572089,4797362⟩,
  ⟨4571841,4797125⟩,
  ⟨4571593,4796888⟩,
  ⟨4571345,4796651⟩,
  ⟨4571098,4796414⟩,
  ⟨4570851,4796177⟩,
  ⟨4570603,4795941⟩
]

theorem screenB585100Block01664_01696 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01664 screenB585100Boundary01696 screenB585100Rows01664_01696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 1664 screenB585100Rows01664_01696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows01696_01728 : List CellEndpoint := [
  ⟨4570356,4795705⟩,
  ⟨4570110,4795468⟩,
  ⟨4569863,4795232⟩,
  ⟨4569616,4794996⟩,
  ⟨4569370,4794760⟩,
  ⟨4569123,4794524⟩,
  ⟨4568877,4794289⟩,
  ⟨4568631,4794053⟩,
  ⟨4568385,4793818⟩,
  ⟨4568139,4793582⟩,
  ⟨4567893,4793347⟩,
  ⟨4567648,4793112⟩,
  ⟨4567402,4792877⟩,
  ⟨4567157,4792643⟩,
  ⟨4566912,4792408⟩,
  ⟨4566667,4792173⟩,
  ⟨4566422,4791939⟩,
  ⟨4566177,4791705⟩,
  ⟨4565932,4791471⟩,
  ⟨4565688,4791237⟩,
  ⟨4565443,4791003⟩,
  ⟨4565199,4790769⟩,
  ⟨4564955,4790535⟩,
  ⟨4564711,4790302⟩,
  ⟨4564467,4790068⟩,
  ⟨4564223,4789835⟩,
  ⟨4563980,4789602⟩,
  ⟨4563736,4789369⟩,
  ⟨4563493,4789136⟩,
  ⟨4563250,4788903⟩,
  ⟨4563007,4788671⟩,
  ⟨4562764,4788438⟩
]

theorem screenB585100Block01696_01728 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01696 screenB585100Boundary01728 screenB585100Rows01696_01728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 1696 screenB585100Rows01696_01728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows01728_01760 : List CellEndpoint := [
  ⟨4562521,4788206⟩,
  ⟨4562278,4787974⟩,
  ⟨4562035,4787742⟩,
  ⟨4561793,4787510⟩,
  ⟨4561551,4787278⟩,
  ⟨4561308,4787046⟩,
  ⟨4561066,4786814⟩,
  ⟨4560824,4786583⟩,
  ⟨4560583,4786351⟩,
  ⟨4560341,4786120⟩,
  ⟨4560099,4785889⟩,
  ⟨4559858,4785658⟩,
  ⟨4559616,4785427⟩,
  ⟨4559375,4785196⟩,
  ⟨4559134,4784965⟩,
  ⟨4558893,4784735⟩,
  ⟨4558652,4784505⟩,
  ⟨4558412,4784274⟩,
  ⟨4558171,4784044⟩,
  ⟨4557931,4783814⟩,
  ⟨4557691,4783584⟩,
  ⟨4557450,4783354⟩,
  ⟨4557210,4783125⟩,
  ⟨4556970,4782895⟩,
  ⟨4556731,4782666⟩,
  ⟨4556491,4782436⟩,
  ⟨4556251,4782207⟩,
  ⟨4556012,4781978⟩,
  ⟨4555773,4781749⟩,
  ⟨4555533,4781520⟩,
  ⟨4555294,4781291⟩,
  ⟨4555055,4781063⟩
]

theorem screenB585100Block01728_01760 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01728 screenB585100Boundary01760 screenB585100Rows01728_01760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 1728 screenB585100Rows01728_01760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows01760_01792 : List CellEndpoint := [
  ⟨4554817,4780834⟩,
  ⟨4554578,4780606⟩,
  ⟨4554339,4780378⟩,
  ⟨4554101,4780150⟩,
  ⟨4553863,4779922⟩,
  ⟨4553624,4779694⟩,
  ⟨4553386,4779466⟩,
  ⟨4553148,4779238⟩,
  ⟨4552911,4779011⟩,
  ⟨4552673,4778783⟩,
  ⟨4552435,4778556⟩,
  ⟨4552198,4778329⟩,
  ⟨4551961,4778102⟩,
  ⟨4551723,4777875⟩,
  ⟨4551486,4777648⟩,
  ⟨4551249,4777421⟩,
  ⟨4551012,4777195⟩,
  ⟨4550776,4776968⟩,
  ⟨4550539,4776742⟩,
  ⟨4550303,4776516⟩,
  ⟨4550066,4776290⟩,
  ⟨4549830,4776064⟩,
  ⟨4549594,4775838⟩,
  ⟨4549358,4775612⟩,
  ⟨4549122,4775386⟩,
  ⟨4548886,4775161⟩,
  ⟨4548651,4774935⟩,
  ⟨4548415,4774710⟩,
  ⟨4548180,4774485⟩,
  ⟨4547945,4774260⟩,
  ⟨4547709,4774035⟩,
  ⟨4547474,4773810⟩
]

theorem screenB585100Block01760_01792 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01760 screenB585100Boundary01792 screenB585100Rows01760_01792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 1760 screenB585100Rows01760_01792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows01792_01824 : List CellEndpoint := [
  ⟨4547240,4773585⟩,
  ⟨4547005,4773361⟩,
  ⟨4546770,4773136⟩,
  ⟨4546536,4772912⟩,
  ⟨4546301,4772688⟩,
  ⟨4546067,4772463⟩,
  ⟨4545833,4772239⟩,
  ⟨4545599,4772015⟩,
  ⟨4545365,4771792⟩,
  ⟨4545131,4771568⟩,
  ⟨4544897,4771344⟩,
  ⟨4544663,4771121⟩,
  ⟨4544430,4770898⟩,
  ⟨4544197,4770674⟩,
  ⟨4543963,4770451⟩,
  ⟨4543730,4770228⟩,
  ⟨4543497,4770005⟩,
  ⟨4543264,4769783⟩,
  ⟨4543032,4769560⟩,
  ⟨4542799,4769337⟩,
  ⟨4542566,4769115⟩,
  ⟨4542334,4768893⟩,
  ⟨4542102,4768670⟩,
  ⟨4541870,4768448⟩,
  ⟨4541637,4768226⟩,
  ⟨4541406,4768005⟩,
  ⟨4541174,4767783⟩,
  ⟨4540942,4767561⟩,
  ⟨4540710,4767340⟩,
  ⟨4540479,4767118⟩,
  ⟨4540248,4766897⟩,
  ⟨4540016,4766676⟩
]

theorem screenB585100Block01792_01824 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01792 screenB585100Boundary01824 screenB585100Rows01792_01824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 1792 screenB585100Rows01792_01824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows01824_01856 : List CellEndpoint := [
  ⟨4539785,4766455⟩,
  ⟨4539554,4766234⟩,
  ⟨4539323,4766013⟩,
  ⟨4539092,4765792⟩,
  ⟨4538862,4765571⟩,
  ⟨4538631,4765351⟩,
  ⟨4538401,4765130⟩,
  ⟨4538170,4764910⟩,
  ⟨4537940,4764690⟩,
  ⟨4537710,4764470⟩,
  ⟨4537480,4764250⟩,
  ⟨4537250,4764030⟩,
  ⟨4537021,4763810⟩,
  ⟨4536791,4763591⟩,
  ⟨4536561,4763371⟩,
  ⟨4536332,4763152⟩,
  ⟨4536103,4762932⟩,
  ⟨4535874,4762713⟩,
  ⟨4535644,4762494⟩,
  ⟨4535416,4762275⟩,
  ⟨4535187,4762056⟩,
  ⟨4534958,4761837⟩,
  ⟨4534729,4761619⟩,
  ⟨4534501,4761400⟩,
  ⟨4534272,4761182⟩,
  ⟨4534044,4760964⟩,
  ⟨4533816,4760745⟩,
  ⟨4533588,4760527⟩,
  ⟨4533360,4760309⟩,
  ⟨4533132,4760091⟩,
  ⟨4532904,4759874⟩,
  ⟨4532677,4759656⟩
]

theorem screenB585100Block01824_01856 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01824 screenB585100Boundary01856 screenB585100Rows01824_01856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 1824 screenB585100Rows01824_01856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows01856_01888 : List CellEndpoint := [
  ⟨4532449,4759438⟩,
  ⟨4532222,4759221⟩,
  ⟨4531995,4759003⟩,
  ⟨4531768,4758786⟩,
  ⟨4531541,4758569⟩,
  ⟨4531314,4758352⟩,
  ⟨4531087,4758135⟩,
  ⟨4530860,4757918⟩,
  ⟨4530634,4757702⟩,
  ⟨4530407,4757485⟩,
  ⟨4530181,4757269⟩,
  ⟨4529954,4757052⟩,
  ⟨4529728,4756836⟩,
  ⟨4529502,4756620⟩,
  ⟨4529276,4756404⟩,
  ⟨4529050,4756188⟩,
  ⟨4528825,4755972⟩,
  ⟨4528599,4755756⟩,
  ⟨4528374,4755540⟩,
  ⟨4528148,4755325⟩,
  ⟨4527923,4755109⟩,
  ⟨4527698,4754894⟩,
  ⟨4527473,4754679⟩,
  ⟨4527248,4754464⟩,
  ⟨4527023,4754249⟩,
  ⟨4526798,4754034⟩,
  ⟨4526574,4753819⟩,
  ⟨4526349,4753604⟩,
  ⟨4526125,4753390⟩,
  ⟨4525900,4753175⟩,
  ⟨4525676,4752961⟩,
  ⟨4525452,4752747⟩
]

theorem screenB585100Block01856_01888 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01856 screenB585100Boundary01888 screenB585100Rows01856_01888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 1856 screenB585100Rows01856_01888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows01888_01920 : List CellEndpoint := [
  ⟨4525228,4752533⟩,
  ⟨4525004,4752318⟩,
  ⟨4524781,4752105⟩,
  ⟨4524557,4751891⟩,
  ⟨4524334,4751677⟩,
  ⟨4524110,4751463⟩,
  ⟨4523887,4751250⟩,
  ⟨4523664,4751036⟩,
  ⟨4523440,4750823⟩,
  ⟨4523217,4750610⟩,
  ⟨4522995,4750397⟩,
  ⟨4522772,4750184⟩,
  ⟨4522549,4749971⟩,
  ⟨4522327,4749758⟩,
  ⟨4522104,4749545⟩,
  ⟨4521882,4749333⟩,
  ⟨4521660,4749120⟩,
  ⟨4521437,4748908⟩,
  ⟨4521215,4748695⟩,
  ⟨4520993,4748483⟩,
  ⟨4520772,4748271⟩,
  ⟨4520550,4748059⟩,
  ⟨4520328,4747847⟩,
  ⟨4520107,4747635⟩,
  ⟨4519885,4747424⟩,
  ⟨4519664,4747212⟩,
  ⟨4519443,4747001⟩,
  ⟨4519222,4746789⟩,
  ⟨4519001,4746578⟩,
  ⟨4518780,4746367⟩,
  ⟨4518559,4746156⟩,
  ⟨4518339,4745945⟩
]

theorem screenB585100Block01888_01920 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01888 screenB585100Boundary01920 screenB585100Rows01888_01920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 1888 screenB585100Rows01888_01920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows01920_01952 : List CellEndpoint := [
  ⟨4518118,4745734⟩,
  ⟨4517898,4745523⟩,
  ⟨4517677,4745312⟩,
  ⟨4517457,4745102⟩,
  ⟨4517237,4744891⟩,
  ⟨4517017,4744681⟩,
  ⟨4516797,4744471⟩,
  ⟨4516577,4744261⟩,
  ⟨4516358,4744050⟩,
  ⟨4516138,4743840⟩,
  ⟨4515918,4743631⟩,
  ⟨4515699,4743421⟩,
  ⟨4515480,4743211⟩,
  ⟨4515261,4743002⟩,
  ⟨4515041,4742792⟩,
  ⟨4514822,4742583⟩,
  ⟨4514604,4742373⟩,
  ⟨4514385,4742164⟩,
  ⟨4514166,4741955⟩,
  ⟨4513948,4741746⟩,
  ⟨4513729,4741537⟩,
  ⟨4513511,4741329⟩,
  ⟨4513292,4741120⟩,
  ⟨4513074,4740911⟩,
  ⟨4512856,4740703⟩,
  ⟨4512638,4740495⟩,
  ⟨4512420,4740286⟩,
  ⟨4512203,4740078⟩,
  ⟨4511985,4739870⟩,
  ⟨4511767,4739662⟩,
  ⟨4511550,4739454⟩,
  ⟨4511333,4739246⟩
]

theorem screenB585100Block01920_01952 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01920 screenB585100Boundary01952 screenB585100Rows01920_01952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 1920 screenB585100Rows01920_01952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows01952_01984 : List CellEndpoint := [
  ⟨4511115,4739039⟩,
  ⟨4510898,4738831⟩,
  ⟨4510681,4738624⟩,
  ⟨4510464,4738416⟩,
  ⟨4510247,4738209⟩,
  ⟨4510031,4738002⟩,
  ⟨4509814,4737795⟩,
  ⟨4509598,4737588⟩,
  ⟨4509381,4737381⟩,
  ⟨4509165,4737174⟩,
  ⟨4508949,4736967⟩,
  ⟨4508732,4736761⟩,
  ⟨4508516,4736554⟩,
  ⟨4508300,4736348⟩,
  ⟨4508085,4736141⟩,
  ⟨4507869,4735935⟩,
  ⟨4507653,4735729⟩,
  ⟨4507438,4735523⟩,
  ⟨4507222,4735317⟩,
  ⟨4507007,4735111⟩,
  ⟨4506792,4734905⟩,
  ⟨4506577,4734700⟩,
  ⟨4506362,4734494⟩,
  ⟨4506147,4734289⟩,
  ⟨4505932,4734083⟩,
  ⟨4505717,4733878⟩,
  ⟨4505502,4733673⟩,
  ⟨4505288,4733468⟩,
  ⟨4505073,4733263⟩,
  ⟨4504859,4733058⟩,
  ⟨4504645,4732853⟩,
  ⟨4504431,4732648⟩
]

theorem screenB585100Block01952_01984 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01952 screenB585100Boundary01984 screenB585100Rows01952_01984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 1952 screenB585100Rows01952_01984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows01984_02016 : List CellEndpoint := [
  ⟨4504217,4732444⟩,
  ⟨4504003,4732239⟩,
  ⟨4503789,4732035⟩,
  ⟨4503575,4731831⟩,
  ⟨4503362,4731626⟩,
  ⟨4503148,4731422⟩,
  ⟨4502935,4731218⟩,
  ⟨4502721,4731014⟩,
  ⟨4502508,4730810⟩,
  ⟨4502295,4730607⟩,
  ⟨4502082,4730403⟩,
  ⟨4501869,4730199⟩,
  ⟨4501656,4729996⟩,
  ⟨4501443,4729793⟩,
  ⟨4501230,4729589⟩,
  ⟨4501018,4729386⟩,
  ⟨4500805,4729183⟩,
  ⟨4500593,4728980⟩,
  ⟨4500381,4728777⟩,
  ⟨4500169,4728574⟩,
  ⟨4499956,4728372⟩,
  ⟨4499744,4728169⟩,
  ⟨4499533,4727966⟩,
  ⟨4499321,4727764⟩,
  ⟨4499109,4727562⟩,
  ⟨4498897,4727359⟩,
  ⟨4498686,4727157⟩,
  ⟨4498474,4726955⟩,
  ⟨4498263,4726753⟩,
  ⟨4498052,4726551⟩,
  ⟨4497841,4726349⟩,
  ⟨4497630,4726148⟩
]

theorem screenB585100Block01984_02016 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01984 screenB585100Boundary02016 screenB585100Rows01984_02016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 1984 screenB585100Rows01984_02016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows02016_02048 : List CellEndpoint := [
  ⟨4497419,4725946⟩,
  ⟨4497208,4725745⟩,
  ⟨4496997,4725543⟩,
  ⟨4496787,4725342⟩,
  ⟨4496576,4725141⟩,
  ⟨4496366,4724939⟩,
  ⟨4496155,4724738⟩,
  ⟨4495945,4724537⟩,
  ⟨4495735,4724337⟩,
  ⟨4495525,4724136⟩,
  ⟨4495315,4723935⟩,
  ⟨4495105,4723734⟩,
  ⟨4494895,4723534⟩,
  ⟨4494685,4723334⟩,
  ⟨4494476,4723133⟩,
  ⟨4494266,4722933⟩,
  ⟨4494057,4722733⟩,
  ⟨4493847,4722533⟩,
  ⟨4493638,4722333⟩,
  ⟨4493429,4722133⟩,
  ⟨4493220,4721933⟩,
  ⟨4493011,4721733⟩,
  ⟨4492802,4721534⟩,
  ⟨4492593,4721334⟩,
  ⟨4492385,4721135⟩,
  ⟨4492176,4720936⟩,
  ⟨4491968,4720736⟩,
  ⟨4491759,4720537⟩,
  ⟨4491551,4720338⟩,
  ⟨4491343,4720139⟩,
  ⟨4491135,4719940⟩,
  ⟨4490927,4719741⟩
]

theorem screenB585100Block02016_02048 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02016 screenB585100Boundary02048 screenB585100Rows02016_02048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 2016 screenB585100Rows02016_02048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows01024_01088 : List CellEndpoint := screenB585100Rows01024_01056++screenB585100Rows01056_01088
theorem screenB585100Block01024_01088 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01024 screenB585100Boundary01088 screenB585100Rows01024_01088 :=
  screenB585100Block01024_01056.append screenB585100Block01056_01088

def screenB585100Rows01088_01152 : List CellEndpoint := screenB585100Rows01088_01120++screenB585100Rows01120_01152
theorem screenB585100Block01088_01152 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01088 screenB585100Boundary01152 screenB585100Rows01088_01152 :=
  screenB585100Block01088_01120.append screenB585100Block01120_01152

def screenB585100Rows01024_01152 : List CellEndpoint := screenB585100Rows01024_01088++screenB585100Rows01088_01152
theorem screenB585100Block01024_01152 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01024 screenB585100Boundary01152 screenB585100Rows01024_01152 :=
  screenB585100Block01024_01088.append screenB585100Block01088_01152

def screenB585100Rows01152_01216 : List CellEndpoint := screenB585100Rows01152_01184++screenB585100Rows01184_01216
theorem screenB585100Block01152_01216 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01152 screenB585100Boundary01216 screenB585100Rows01152_01216 :=
  screenB585100Block01152_01184.append screenB585100Block01184_01216

def screenB585100Rows01216_01280 : List CellEndpoint := screenB585100Rows01216_01248++screenB585100Rows01248_01280
theorem screenB585100Block01216_01280 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01216 screenB585100Boundary01280 screenB585100Rows01216_01280 :=
  screenB585100Block01216_01248.append screenB585100Block01248_01280

def screenB585100Rows01152_01280 : List CellEndpoint := screenB585100Rows01152_01216++screenB585100Rows01216_01280
theorem screenB585100Block01152_01280 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01152 screenB585100Boundary01280 screenB585100Rows01152_01280 :=
  screenB585100Block01152_01216.append screenB585100Block01216_01280

def screenB585100Rows01024_01280 : List CellEndpoint := screenB585100Rows01024_01152++screenB585100Rows01152_01280
theorem screenB585100Block01024_01280 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01024 screenB585100Boundary01280 screenB585100Rows01024_01280 :=
  screenB585100Block01024_01152.append screenB585100Block01152_01280

def screenB585100Rows01280_01344 : List CellEndpoint := screenB585100Rows01280_01312++screenB585100Rows01312_01344
theorem screenB585100Block01280_01344 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01280 screenB585100Boundary01344 screenB585100Rows01280_01344 :=
  screenB585100Block01280_01312.append screenB585100Block01312_01344

def screenB585100Rows01344_01408 : List CellEndpoint := screenB585100Rows01344_01376++screenB585100Rows01376_01408
theorem screenB585100Block01344_01408 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01344 screenB585100Boundary01408 screenB585100Rows01344_01408 :=
  screenB585100Block01344_01376.append screenB585100Block01376_01408

def screenB585100Rows01280_01408 : List CellEndpoint := screenB585100Rows01280_01344++screenB585100Rows01344_01408
theorem screenB585100Block01280_01408 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01280 screenB585100Boundary01408 screenB585100Rows01280_01408 :=
  screenB585100Block01280_01344.append screenB585100Block01344_01408

def screenB585100Rows01408_01472 : List CellEndpoint := screenB585100Rows01408_01440++screenB585100Rows01440_01472
theorem screenB585100Block01408_01472 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01408 screenB585100Boundary01472 screenB585100Rows01408_01472 :=
  screenB585100Block01408_01440.append screenB585100Block01440_01472

def screenB585100Rows01472_01536 : List CellEndpoint := screenB585100Rows01472_01504++screenB585100Rows01504_01536
theorem screenB585100Block01472_01536 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01472 screenB585100Boundary01536 screenB585100Rows01472_01536 :=
  screenB585100Block01472_01504.append screenB585100Block01504_01536

def screenB585100Rows01408_01536 : List CellEndpoint := screenB585100Rows01408_01472++screenB585100Rows01472_01536
theorem screenB585100Block01408_01536 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01408 screenB585100Boundary01536 screenB585100Rows01408_01536 :=
  screenB585100Block01408_01472.append screenB585100Block01472_01536

def screenB585100Rows01280_01536 : List CellEndpoint := screenB585100Rows01280_01408++screenB585100Rows01408_01536
theorem screenB585100Block01280_01536 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01280 screenB585100Boundary01536 screenB585100Rows01280_01536 :=
  screenB585100Block01280_01408.append screenB585100Block01408_01536

def screenB585100Rows01024_01536 : List CellEndpoint := screenB585100Rows01024_01280++screenB585100Rows01280_01536
theorem screenB585100Block01024_01536 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01024 screenB585100Boundary01536 screenB585100Rows01024_01536 :=
  screenB585100Block01024_01280.append screenB585100Block01280_01536

def screenB585100Rows01536_01600 : List CellEndpoint := screenB585100Rows01536_01568++screenB585100Rows01568_01600
theorem screenB585100Block01536_01600 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01536 screenB585100Boundary01600 screenB585100Rows01536_01600 :=
  screenB585100Block01536_01568.append screenB585100Block01568_01600

def screenB585100Rows01600_01664 : List CellEndpoint := screenB585100Rows01600_01632++screenB585100Rows01632_01664
theorem screenB585100Block01600_01664 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01600 screenB585100Boundary01664 screenB585100Rows01600_01664 :=
  screenB585100Block01600_01632.append screenB585100Block01632_01664

def screenB585100Rows01536_01664 : List CellEndpoint := screenB585100Rows01536_01600++screenB585100Rows01600_01664
theorem screenB585100Block01536_01664 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01536 screenB585100Boundary01664 screenB585100Rows01536_01664 :=
  screenB585100Block01536_01600.append screenB585100Block01600_01664

def screenB585100Rows01664_01728 : List CellEndpoint := screenB585100Rows01664_01696++screenB585100Rows01696_01728
theorem screenB585100Block01664_01728 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01664 screenB585100Boundary01728 screenB585100Rows01664_01728 :=
  screenB585100Block01664_01696.append screenB585100Block01696_01728

def screenB585100Rows01728_01792 : List CellEndpoint := screenB585100Rows01728_01760++screenB585100Rows01760_01792
theorem screenB585100Block01728_01792 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01728 screenB585100Boundary01792 screenB585100Rows01728_01792 :=
  screenB585100Block01728_01760.append screenB585100Block01760_01792

def screenB585100Rows01664_01792 : List CellEndpoint := screenB585100Rows01664_01728++screenB585100Rows01728_01792
theorem screenB585100Block01664_01792 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01664 screenB585100Boundary01792 screenB585100Rows01664_01792 :=
  screenB585100Block01664_01728.append screenB585100Block01728_01792

def screenB585100Rows01536_01792 : List CellEndpoint := screenB585100Rows01536_01664++screenB585100Rows01664_01792
theorem screenB585100Block01536_01792 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01536 screenB585100Boundary01792 screenB585100Rows01536_01792 :=
  screenB585100Block01536_01664.append screenB585100Block01664_01792

def screenB585100Rows01792_01856 : List CellEndpoint := screenB585100Rows01792_01824++screenB585100Rows01824_01856
theorem screenB585100Block01792_01856 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01792 screenB585100Boundary01856 screenB585100Rows01792_01856 :=
  screenB585100Block01792_01824.append screenB585100Block01824_01856

def screenB585100Rows01856_01920 : List CellEndpoint := screenB585100Rows01856_01888++screenB585100Rows01888_01920
theorem screenB585100Block01856_01920 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01856 screenB585100Boundary01920 screenB585100Rows01856_01920 :=
  screenB585100Block01856_01888.append screenB585100Block01888_01920

def screenB585100Rows01792_01920 : List CellEndpoint := screenB585100Rows01792_01856++screenB585100Rows01856_01920
theorem screenB585100Block01792_01920 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01792 screenB585100Boundary01920 screenB585100Rows01792_01920 :=
  screenB585100Block01792_01856.append screenB585100Block01856_01920

def screenB585100Rows01920_01984 : List CellEndpoint := screenB585100Rows01920_01952++screenB585100Rows01952_01984
theorem screenB585100Block01920_01984 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01920 screenB585100Boundary01984 screenB585100Rows01920_01984 :=
  screenB585100Block01920_01952.append screenB585100Block01952_01984

def screenB585100Rows01984_02048 : List CellEndpoint := screenB585100Rows01984_02016++screenB585100Rows02016_02048
theorem screenB585100Block01984_02048 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01984 screenB585100Boundary02048 screenB585100Rows01984_02048 :=
  screenB585100Block01984_02016.append screenB585100Block02016_02048

def screenB585100Rows01920_02048 : List CellEndpoint := screenB585100Rows01920_01984++screenB585100Rows01984_02048
theorem screenB585100Block01920_02048 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01920 screenB585100Boundary02048 screenB585100Rows01920_02048 :=
  screenB585100Block01920_01984.append screenB585100Block01984_02048

def screenB585100Rows01792_02048 : List CellEndpoint := screenB585100Rows01792_01920++screenB585100Rows01920_02048
theorem screenB585100Block01792_02048 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01792 screenB585100Boundary02048 screenB585100Rows01792_02048 :=
  screenB585100Block01792_01920.append screenB585100Block01920_02048

def screenB585100Rows01536_02048 : List CellEndpoint := screenB585100Rows01536_01792++screenB585100Rows01792_02048
theorem screenB585100Block01536_02048 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01536 screenB585100Boundary02048 screenB585100Rows01536_02048 :=
  screenB585100Block01536_01792.append screenB585100Block01792_02048

def screenB585100Rows01024_02048 : List CellEndpoint := screenB585100Rows01024_01536++screenB585100Rows01536_02048
theorem screenB585100Block01024_02048 : GridCertificateBlock screenB585100Parameters screenB585100Boundary01024 screenB585100Boundary02048 screenB585100Rows01024_02048 :=
  screenB585100Block01024_01536.append screenB585100Block01536_02048

end V8.RealModel.ScreenGrid
