import V8Math.ScreenB541500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB541500Rows01024_01056 : List CellEndpoint := [
  ⟨4761597,4979053⟩,
  ⟨4761204,4978675⟩,
  ⟨4760811,4978298⟩,
  ⟨4760418,4977921⟩,
  ⟨4760025,4977544⟩,
  ⟨4759633,4977167⟩,
  ⟨4759242,4976791⟩,
  ⟨4758850,4976415⟩,
  ⟨4758459,4976040⟩,
  ⟨4758068,4975665⟩,
  ⟨4757678,4975290⟩,
  ⟨4757288,4974915⟩,
  ⟨4756898,4974541⟩,
  ⟨4756509,4974167⟩,
  ⟨4756120,4973794⟩,
  ⟨4755732,4973421⟩,
  ⟨4755343,4973048⟩,
  ⟨4754955,4972675⟩,
  ⟨4754568,4972303⟩,
  ⟨4754180,4971931⟩,
  ⟨4753794,4971560⟩,
  ⟨4753407,4971189⟩,
  ⟨4753021,4970818⟩,
  ⟨4752635,4970447⟩,
  ⟨4752249,4970077⟩,
  ⟨4751864,4969707⟩,
  ⟨4751479,4969338⟩,
  ⟨4751095,4968969⟩,
  ⟨4750710,4968600⟩,
  ⟨4750327,4968231⟩,
  ⟨4749943,4967863⟩,
  ⟨4749560,4967495⟩
]

theorem screenB541500Block01024_01056 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01024 screenB541500Boundary01056 screenB541500Rows01024_01056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 1024 screenB541500Rows01024_01056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows01056_01088 : List CellEndpoint := [
  ⟨4749177,4967127⟩,
  ⟨4748794,4966760⟩,
  ⟨4748412,4966393⟩,
  ⟨4748030,4966027⟩,
  ⟨4747649,4965660⟩,
  ⟨4747268,4965294⟩,
  ⟨4746887,4964929⟩,
  ⟨4746506,4964563⟩,
  ⟨4746126,4964198⟩,
  ⟨4745746,4963834⟩,
  ⟨4745367,4963469⟩,
  ⟨4744987,4963105⟩,
  ⟨4744608,4962741⟩,
  ⟨4744230,4962378⟩,
  ⟨4743852,4962015⟩,
  ⟨4743474,4961652⟩,
  ⟨4743096,4961290⟩,
  ⟨4742719,4960927⟩,
  ⟨4742342,4960566⟩,
  ⟨4741965,4960204⟩,
  ⟨4741589,4959843⟩,
  ⟨4741213,4959482⟩,
  ⟨4740837,4959121⟩,
  ⟨4740462,4958761⟩,
  ⟨4740087,4958401⟩,
  ⟨4739712,4958041⟩,
  ⟨4739338,4957682⟩,
  ⟨4738964,4957323⟩,
  ⟨4738590,4956964⟩,
  ⟨4738217,4956606⟩,
  ⟨4737843,4956247⟩,
  ⟨4737471,4955890⟩
]

theorem screenB541500Block01056_01088 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01056 screenB541500Boundary01088 screenB541500Rows01056_01088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 1056 screenB541500Rows01056_01088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows01088_01120 : List CellEndpoint := [
  ⟨4737098,4955532⟩,
  ⟨4736726,4955175⟩,
  ⟨4736354,4954818⟩,
  ⟨4735983,4954461⟩,
  ⟨4735611,4954105⟩,
  ⟨4735240,4953749⟩,
  ⟨4734870,4953393⟩,
  ⟨4734500,4953038⟩,
  ⟨4734130,4952683⟩,
  ⟨4733760,4952328⟩,
  ⟨4733390,4951973⟩,
  ⟨4733021,4951619⟩,
  ⟨4732653,4951265⟩,
  ⟨4732284,4950912⟩,
  ⟨4731916,4950558⟩,
  ⟨4731548,4950205⟩,
  ⟨4731181,4949852⟩,
  ⟨4730814,4949500⟩,
  ⟨4730447,4949148⟩,
  ⟨4730080,4948796⟩,
  ⟨4729714,4948444⟩,
  ⟨4729348,4948093⟩,
  ⟨4728982,4947742⟩,
  ⟨4728617,4947392⟩,
  ⟨4728252,4947041⟩,
  ⟨4727887,4946691⟩,
  ⟨4727522,4946341⟩,
  ⟨4727158,4945992⟩,
  ⟨4726794,4945643⟩,
  ⟨4726431,4945294⟩,
  ⟨4726067,4944945⟩,
  ⟨4725704,4944597⟩
]

theorem screenB541500Block01088_01120 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01088 screenB541500Boundary01120 screenB541500Rows01088_01120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 1088 screenB541500Rows01088_01120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows01120_01152 : List CellEndpoint := [
  ⟨4725342,4944249⟩,
  ⟨4724979,4943901⟩,
  ⟨4724617,4943553⟩,
  ⟨4724256,4943206⟩,
  ⟨4723894,4942859⟩,
  ⟨4723533,4942513⟩,
  ⟨4723172,4942166⟩,
  ⟨4722811,4941820⟩,
  ⟨4722451,4941474⟩,
  ⟨4722091,4941129⟩,
  ⟨4721731,4940784⟩,
  ⟨4721372,4940439⟩,
  ⟨4721013,4940094⟩,
  ⟨4720654,4939750⟩,
  ⟨4720295,4939406⟩,
  ⟨4719937,4939062⟩,
  ⟨4719579,4938718⟩,
  ⟨4719221,4938375⟩,
  ⟨4718864,4938032⟩,
  ⟨4718507,4937690⟩,
  ⟨4718150,4937347⟩,
  ⟨4717793,4937005⟩,
  ⟨4717437,4936663⟩,
  ⟨4717081,4936322⟩,
  ⟨4716726,4935980⟩,
  ⟨4716370,4935639⟩,
  ⟨4716015,4935299⟩,
  ⟨4715660,4934958⟩,
  ⟨4715306,4934618⟩,
  ⟨4714951,4934278⟩,
  ⟨4714597,4933938⟩,
  ⟨4714244,4933599⟩
]

theorem screenB541500Block01120_01152 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01120 screenB541500Boundary01152 screenB541500Rows01120_01152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 1120 screenB541500Rows01120_01152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows01152_01184 : List CellEndpoint := [
  ⟨4713890,4933260⟩,
  ⟨4713537,4932921⟩,
  ⟨4713184,4932583⟩,
  ⟨4712832,4932244⟩,
  ⟨4712480,4931906⟩,
  ⟨4712128,4931569⟩,
  ⟨4711776,4931231⟩,
  ⟨4711424,4930894⟩,
  ⟨4711073,4930557⟩,
  ⟨4710722,4930220⟩,
  ⟨4710372,4929884⟩,
  ⟨4710021,4929548⟩,
  ⟨4709671,4929212⟩,
  ⟨4709322,4928876⟩,
  ⟨4708972,4928541⟩,
  ⟨4708623,4928206⟩,
  ⟨4708274,4927871⟩,
  ⟨4707925,4927537⟩,
  ⟨4707577,4927202⟩,
  ⟨4707229,4926869⟩,
  ⟨4706881,4926535⟩,
  ⟨4706533,4926201⟩,
  ⟨4706186,4925868⟩,
  ⟨4705839,4925535⟩,
  ⟨4705492,4925203⟩,
  ⟨4705146,4924870⟩,
  ⟨4704799,4924538⟩,
  ⟨4704453,4924206⟩,
  ⟨4704108,4923874⟩,
  ⟨4703762,4923543⟩,
  ⟨4703417,4923212⟩,
  ⟨4703072,4922881⟩
]

theorem screenB541500Block01152_01184 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01152 screenB541500Boundary01184 screenB541500Rows01152_01184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 1152 screenB541500Rows01152_01184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows01184_01216 : List CellEndpoint := [
  ⟨4702728,4922551⟩,
  ⟨4702383,4922220⟩,
  ⟨4702039,4921890⟩,
  ⟨4701695,4921560⟩,
  ⟨4701352,4921231⟩,
  ⟨4701009,4920901⟩,
  ⟨4700666,4920572⟩,
  ⟨4700323,4920244⟩,
  ⟨4699980,4919915⟩,
  ⟨4699638,4919587⟩,
  ⟨4699296,4919259⟩,
  ⟨4698954,4918931⟩,
  ⟨4698613,4918603⟩,
  ⟨4698272,4918276⟩,
  ⟨4697931,4917949⟩,
  ⟨4697590,4917622⟩,
  ⟨4697250,4917296⟩,
  ⟨4696910,4916970⟩,
  ⟨4696570,4916644⟩,
  ⟨4696230,4916318⟩,
  ⟨4695891,4915992⟩,
  ⟨4695552,4915667⟩,
  ⟨4695213,4915342⟩,
  ⟨4694874,4915017⟩,
  ⟨4694536,4914693⟩,
  ⟨4694198,4914369⟩,
  ⟨4693860,4914045⟩,
  ⟨4693523,4913721⟩,
  ⟨4693185,4913397⟩,
  ⟨4692848,4913074⟩,
  ⟨4692512,4912751⟩,
  ⟨4692175,4912428⟩
]

theorem screenB541500Block01184_01216 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01184 screenB541500Boundary01216 screenB541500Rows01184_01216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 1184 screenB541500Rows01184_01216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows01216_01248 : List CellEndpoint := [
  ⟨4691839,4912106⟩,
  ⟨4691503,4911784⟩,
  ⟨4691167,4911462⟩,
  ⟨4690832,4911140⟩,
  ⟨4690496,4910818⟩,
  ⟨4690161,4910497⟩,
  ⟨4689827,4910176⟩,
  ⟨4689492,4909855⟩,
  ⟨4689158,4909534⟩,
  ⟨4688824,4909214⟩,
  ⟨4688490,4908894⟩,
  ⟨4688157,4908574⟩,
  ⟨4687823,4908255⟩,
  ⟨4687490,4907935⟩,
  ⟨4687158,4907616⟩,
  ⟨4686825,4907297⟩,
  ⟨4686493,4906979⟩,
  ⟨4686161,4906660⟩,
  ⟨4685829,4906342⟩,
  ⟨4685498,4906024⟩,
  ⟨4685166,4905706⟩,
  ⟨4684835,4905389⟩,
  ⟨4684505,4905072⟩,
  ⟨4684174,4904755⟩,
  ⟨4683844,4904438⟩,
  ⟨4683514,4904122⟩,
  ⟨4683184,4903805⟩,
  ⟨4682854,4903489⟩,
  ⟨4682525,4903173⟩,
  ⟨4682196,4902858⟩,
  ⟨4681867,4902543⟩,
  ⟨4681539,4902227⟩
]

theorem screenB541500Block01216_01248 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01216 screenB541500Boundary01248 screenB541500Rows01216_01248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 1216 screenB541500Rows01216_01248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows01248_01280 : List CellEndpoint := [
  ⟨4681210,4901913⟩,
  ⟨4680882,4901598⟩,
  ⟨4680554,4901284⟩,
  ⟨4680227,4900969⟩,
  ⟨4679899,4900655⟩,
  ⟨4679572,4900342⟩,
  ⟨4679245,4900028⟩,
  ⟨4678919,4899715⟩,
  ⟨4678592,4899402⟩,
  ⟨4678266,4899089⟩,
  ⟨4677940,4898777⟩,
  ⟨4677614,4898464⟩,
  ⟨4677289,4898152⟩,
  ⟨4676964,4897841⟩,
  ⟨4676639,4897529⟩,
  ⟨4676314,4897218⟩,
  ⟨4675989,4896906⟩,
  ⟨4675665,4896595⟩,
  ⟨4675341,4896285⟩,
  ⟨4675017,4895974⟩,
  ⟨4674694,4895664⟩,
  ⟨4674370,4895354⟩,
  ⟨4674047,4895044⟩,
  ⟨4673724,4894735⟩,
  ⟨4673402,4894425⟩,
  ⟨4673079,4894116⟩,
  ⟨4672757,4893807⟩,
  ⟨4672435,4893498⟩,
  ⟨4672113,4893190⟩,
  ⟨4671792,4892882⟩,
  ⟨4671471,4892574⟩,
  ⟨4671150,4892266⟩
]

theorem screenB541500Block01248_01280 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01248 screenB541500Boundary01280 screenB541500Rows01248_01280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 1248 screenB541500Rows01248_01280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows01280_01312 : List CellEndpoint := [
  ⟨4670829,4891958⟩,
  ⟨4670508,4891651⟩,
  ⟨4670188,4891344⟩,
  ⟨4669868,4891037⟩,
  ⟨4669548,4890730⟩,
  ⟨4669228,4890424⟩,
  ⟨4668909,4890118⟩,
  ⟨4668590,4889812⟩,
  ⟨4668271,4889506⟩,
  ⟨4667952,4889200⟩,
  ⟨4667634,4888895⟩,
  ⟨4667315,4888590⟩,
  ⟨4666997,4888285⟩,
  ⟨4666679,4887980⟩,
  ⟨4666362,4887676⟩,
  ⟨4666044,4887371⟩,
  ⟨4665727,4887067⟩,
  ⟨4665410,4886764⟩,
  ⟨4665094,4886460⟩,
  ⟨4664777,4886156⟩,
  ⟨4664461,4885853⟩,
  ⟨4664145,4885550⟩,
  ⟨4663829,4885248⟩,
  ⟨4663513,4884945⟩,
  ⟨4663198,4884643⟩,
  ⟨4662883,4884341⟩,
  ⟨4662568,4884039⟩,
  ⟨4662253,4883737⟩,
  ⟨4661939,4883436⟩,
  ⟨4661625,4883134⟩,
  ⟨4661311,4882833⟩,
  ⟨4660997,4882532⟩
]

theorem screenB541500Block01280_01312 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01280 screenB541500Boundary01312 screenB541500Rows01280_01312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 1280 screenB541500Rows01280_01312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows01312_01344 : List CellEndpoint := [
  ⟨4660683,4882232⟩,
  ⟨4660370,4881931⟩,
  ⟨4660057,4881631⟩,
  ⟨4659744,4881331⟩,
  ⟨4659431,4881031⟩,
  ⟨4659118,4880732⟩,
  ⟨4658806,4880433⟩,
  ⟨4658494,4880133⟩,
  ⟨4658182,4879834⟩,
  ⟨4657871,4879536⟩,
  ⟨4657559,4879237⟩,
  ⟨4657248,4878939⟩,
  ⟨4656937,4878641⟩,
  ⟨4656626,4878343⟩,
  ⟨4656316,4878045⟩,
  ⟨4656005,4877748⟩,
  ⟨4655695,4877451⟩,
  ⟨4655385,4877154⟩,
  ⟨4655076,4876857⟩,
  ⟨4654766,4876560⟩,
  ⟨4654457,4876264⟩,
  ⟨4654148,4875967⟩,
  ⟨4653839,4875671⟩,
  ⟨4653530,4875375⟩,
  ⟨4653222,4875080⟩,
  ⟨4652914,4874784⟩,
  ⟨4652606,4874489⟩,
  ⟨4652298,4874194⟩,
  ⟨4651990,4873899⟩,
  ⟨4651683,4873605⟩,
  ⟨4651376,4873310⟩,
  ⟨4651069,4873016⟩
]

theorem screenB541500Block01312_01344 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01312 screenB541500Boundary01344 screenB541500Rows01312_01344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 1312 screenB541500Rows01312_01344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows01344_01376 : List CellEndpoint := [
  ⟨4650762,4872722⟩,
  ⟨4650455,4872428⟩,
  ⟨4650149,4872135⟩,
  ⟨4649843,4871842⟩,
  ⟨4649537,4871548⟩,
  ⟨4649231,4871255⟩,
  ⟨4648926,4870963⟩,
  ⟨4648621,4870670⟩,
  ⟨4648316,4870378⟩,
  ⟨4648011,4870085⟩,
  ⟨4647706,4869793⟩,
  ⟨4647402,4869502⟩,
  ⟨4647097,4869210⟩,
  ⟨4646793,4868919⟩,
  ⟨4646489,4868628⟩,
  ⟨4646186,4868337⟩,
  ⟨4645882,4868046⟩,
  ⟨4645579,4867755⟩,
  ⟨4645276,4867465⟩,
  ⟨4644973,4867175⟩,
  ⟨4644671,4866885⟩,
  ⟨4644368,4866595⟩,
  ⟨4644066,4866305⟩,
  ⟨4643764,4866016⟩,
  ⟨4643462,4865727⟩,
  ⟨4643161,4865438⟩,
  ⟨4642859,4865149⟩,
  ⟨4642558,4864860⟩,
  ⟨4642257,4864572⟩,
  ⟨4641956,4864283⟩,
  ⟨4641656,4863995⟩,
  ⟨4641355,4863707⟩
]

theorem screenB541500Block01344_01376 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01344 screenB541500Boundary01376 screenB541500Rows01344_01376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 1344 screenB541500Rows01344_01376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows01376_01408 : List CellEndpoint := [
  ⟨4641055,4863420⟩,
  ⟨4640755,4863132⟩,
  ⟨4640455,4862845⟩,
  ⟨4640156,4862558⟩,
  ⟨4639856,4862271⟩,
  ⟨4639557,4861984⟩,
  ⟨4639258,4861698⟩,
  ⟨4638960,4861412⟩,
  ⟨4638661,4861125⟩,
  ⟨4638363,4860840⟩,
  ⟨4638064,4860554⟩,
  ⟨4637766,4860268⟩,
  ⟨4637469,4859983⟩,
  ⟨4637171,4859698⟩,
  ⟨4636873,4859413⟩,
  ⟨4636576,4859128⟩,
  ⟨4636279,4858843⟩,
  ⟨4635982,4858559⟩,
  ⟨4635686,4858275⟩,
  ⟨4635389,4857991⟩,
  ⟨4635093,4857707⟩,
  ⟨4634797,4857423⟩,
  ⟨4634501,4857140⟩,
  ⟨4634206,4856856⟩,
  ⟨4633910,4856573⟩,
  ⟨4633615,4856290⟩,
  ⟨4633320,4856008⟩,
  ⟨4633025,4855725⟩,
  ⟨4632730,4855443⟩,
  ⟨4632436,4855161⟩,
  ⟨4632141,4854879⟩,
  ⟨4631847,4854597⟩
]

theorem screenB541500Block01376_01408 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01376 screenB541500Boundary01408 screenB541500Rows01376_01408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 1376 screenB541500Rows01376_01408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows01408_01440 : List CellEndpoint := [
  ⟨4631553,4854315⟩,
  ⟨4631260,4854034⟩,
  ⟨4630966,4853753⟩,
  ⟨4630673,4853471⟩,
  ⟨4630380,4853191⟩,
  ⟨4630087,4852910⟩,
  ⟨4629794,4852629⟩,
  ⟨4629501,4852349⟩,
  ⟨4629209,4852069⟩,
  ⟨4628917,4851789⟩,
  ⟨4628625,4851509⟩,
  ⟨4628333,4851230⟩,
  ⟨4628041,4850950⟩,
  ⟨4627750,4850671⟩,
  ⟨4627458,4850392⟩,
  ⟨4627167,4850113⟩,
  ⟨4626876,4849834⟩,
  ⟨4626586,4849556⟩,
  ⟨4626295,4849278⟩,
  ⟨4626005,4848999⟩,
  ⟨4625715,4848721⟩,
  ⟨4625425,4848444⟩,
  ⟨4625135,4848166⟩,
  ⟨4624845,4847889⟩,
  ⟨4624556,4847611⟩,
  ⟨4624267,4847334⟩,
  ⟨4623978,4847057⟩,
  ⟨4623689,4846781⟩,
  ⟨4623400,4846504⟩,
  ⟨4623112,4846228⟩,
  ⟨4622823,4845952⟩,
  ⟨4622535,4845676⟩
]

theorem screenB541500Block01408_01440 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01408 screenB541500Boundary01440 screenB541500Rows01408_01440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 1408 screenB541500Rows01408_01440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows01440_01472 : List CellEndpoint := [
  ⟨4622247,4845400⟩,
  ⟨4621960,4845124⟩,
  ⟨4621672,4844849⟩,
  ⟨4621385,4844573⟩,
  ⟨4621098,4844298⟩,
  ⟨4620811,4844023⟩,
  ⟨4620524,4843749⟩,
  ⟨4620237,4843474⟩,
  ⟨4619951,4843200⟩,
  ⟨4619664,4842925⟩,
  ⟨4619378,4842651⟩,
  ⟨4619092,4842377⟩,
  ⟨4618807,4842104⟩,
  ⟨4618521,4841830⟩,
  ⟨4618236,4841557⟩,
  ⟨4617950,4841284⟩,
  ⟨4617665,4841011⟩,
  ⟨4617380,4840738⟩,
  ⟨4617096,4840465⟩,
  ⟨4616811,4840193⟩,
  ⟨4616527,4839920⟩,
  ⟨4616243,4839648⟩,
  ⟨4615959,4839376⟩,
  ⟨4615675,4839104⟩,
  ⟨4615392,4838833⟩,
  ⟨4615108,4838561⟩,
  ⟨4614825,4838290⟩,
  ⟨4614542,4838019⟩,
  ⟨4614259,4837748⟩,
  ⟨4613976,4837477⟩,
  ⟨4613694,4837206⟩,
  ⟨4613411,4836936⟩
]

theorem screenB541500Block01440_01472 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01440 screenB541500Boundary01472 screenB541500Rows01440_01472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 1440 screenB541500Rows01440_01472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows01472_01504 : List CellEndpoint := [
  ⟨4613129,4836666⟩,
  ⟨4612847,4836396⟩,
  ⟨4612565,4836126⟩,
  ⟨4612284,4835856⟩,
  ⟨4612002,4835586⟩,
  ⟨4611721,4835317⟩,
  ⟨4611440,4835048⟩,
  ⟨4611159,4834779⟩,
  ⟨4610878,4834510⟩,
  ⟨4610597,4834241⟩,
  ⟨4610317,4833972⟩,
  ⟨4610037,4833704⟩,
  ⟨4609757,4833436⟩,
  ⟨4609477,4833168⟩,
  ⟨4609197,4832900⟩,
  ⟨4608917,4832632⟩,
  ⟨4608638,4832364⟩,
  ⟨4608359,4832097⟩,
  ⟨4608080,4831830⟩,
  ⟨4607801,4831562⟩,
  ⟨4607522,4831296⟩,
  ⟨4607243,4831029⟩,
  ⟨4606965,4830762⟩,
  ⟨4606687,4830496⟩,
  ⟨4606409,4830229⟩,
  ⟨4606131,4829963⟩,
  ⟨4605853,4829697⟩,
  ⟨4605576,4829432⟩,
  ⟨4605298,4829166⟩,
  ⟨4605021,4828901⟩,
  ⟨4604744,4828635⟩,
  ⟨4604467,4828370⟩
]

theorem screenB541500Block01472_01504 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01472 screenB541500Boundary01504 screenB541500Rows01472_01504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 1472 screenB541500Rows01472_01504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows01504_01536 : List CellEndpoint := [
  ⟨4604191,4828105⟩,
  ⟨4603914,4827840⟩,
  ⟨4603638,4827576⟩,
  ⟨4603362,4827311⟩,
  ⟨4603086,4827047⟩,
  ⟨4602810,4826783⟩,
  ⟨4602534,4826519⟩,
  ⟨4602259,4826255⟩,
  ⟨4601983,4825991⟩,
  ⟨4601708,4825728⟩,
  ⟨4601433,4825465⟩,
  ⟨4601158,4825201⟩,
  ⟨4600884,4824938⟩,
  ⟨4600609,4824676⟩,
  ⟨4600335,4824413⟩,
  ⟨4600061,4824150⟩,
  ⟨4599787,4823888⟩,
  ⟨4599513,4823626⟩,
  ⟨4599239,4823364⟩,
  ⟨4598966,4823102⟩,
  ⟨4598692,4822840⟩,
  ⟨4598419,4822578⟩,
  ⟨4598146,4822317⟩,
  ⟨4597873,4822056⟩,
  ⟨4597601,4821795⟩,
  ⟨4597328,4821534⟩,
  ⟨4597056,4821273⟩,
  ⟨4596783,4821012⟩,
  ⟨4596511,4820752⟩,
  ⟨4596239,4820491⟩,
  ⟨4595968,4820231⟩,
  ⟨4595696,4819971⟩
]

theorem screenB541500Block01504_01536 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01504 screenB541500Boundary01536 screenB541500Rows01504_01536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 1504 screenB541500Rows01504_01536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows01536_01568 : List CellEndpoint := [
  ⟨4595425,4819711⟩,
  ⟨4595154,4819452⟩,
  ⟨4594883,4819192⟩,
  ⟨4594612,4818933⟩,
  ⟨4594341,4818673⟩,
  ⟨4594070,4818414⟩,
  ⟨4593800,4818155⟩,
  ⟨4593530,4817897⟩,
  ⟨4593259,4817638⟩,
  ⟨4592990,4817380⟩,
  ⟨4592720,4817121⟩,
  ⟨4592450,4816863⟩,
  ⟨4592181,4816605⟩,
  ⟨4591911,4816347⟩,
  ⟨4591642,4816090⟩,
  ⟨4591373,4815832⟩,
  ⟨4591104,4815575⟩,
  ⟨4590836,4815317⟩,
  ⟨4590567,4815060⟩,
  ⟨4590299,4814803⟩,
  ⟨4590031,4814547⟩,
  ⟨4589763,4814290⟩,
  ⟨4589495,4814034⟩,
  ⟨4589227,4813777⟩,
  ⟨4588959,4813521⟩,
  ⟨4588692,4813265⟩,
  ⟨4588425,4813009⟩,
  ⟨4588158,4812754⟩,
  ⟨4587891,4812498⟩,
  ⟨4587624,4812243⟩,
  ⟨4587357,4811987⟩,
  ⟨4587091,4811732⟩
]

theorem screenB541500Block01536_01568 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01536 screenB541500Boundary01568 screenB541500Rows01536_01568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 1536 screenB541500Rows01536_01568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows01568_01600 : List CellEndpoint := [
  ⟨4586825,4811477⟩,
  ⟨4586558,4811222⟩,
  ⟨4586292,4810968⟩,
  ⟨4586027,4810713⟩,
  ⟨4585761,4810459⟩,
  ⟨4585495,4810205⟩,
  ⟨4585230,4809951⟩,
  ⟨4584965,4809697⟩,
  ⟨4584700,4809443⟩,
  ⟨4584435,4809189⟩,
  ⟨4584170,4808936⟩,
  ⟨4583905,4808683⟩,
  ⟨4583641,4808429⟩,
  ⟨4583377,4808176⟩,
  ⟨4583112,4807924⟩,
  ⟨4582848,4807671⟩,
  ⟨4582585,4807418⟩,
  ⟨4582321,4807166⟩,
  ⟨4582057,4806914⟩,
  ⟨4581794,4806661⟩,
  ⟨4581531,4806409⟩,
  ⟨4581268,4806158⟩,
  ⟨4581005,4805906⟩,
  ⟨4580742,4805654⟩,
  ⟨4580479,4805403⟩,
  ⟨4580217,4805152⟩,
  ⟨4579954,4804901⟩,
  ⟨4579692,4804650⟩,
  ⟨4579430,4804399⟩,
  ⟨4579168,4804148⟩,
  ⟨4578907,4803898⟩,
  ⟨4578645,4803647⟩
]

theorem screenB541500Block01568_01600 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01568 screenB541500Boundary01600 screenB541500Rows01568_01600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 1568 screenB541500Rows01568_01600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows01600_01632 : List CellEndpoint := [
  ⟨4578384,4803397⟩,
  ⟨4578122,4803147⟩,
  ⟨4577861,4802897⟩,
  ⟨4577600,4802647⟩,
  ⟨4577339,4802397⟩,
  ⟨4577079,4802148⟩,
  ⟨4576818,4801898⟩,
  ⟨4576558,4801649⟩,
  ⟨4576297,4801400⟩,
  ⟨4576037,4801151⟩,
  ⟨4575777,4800902⟩,
  ⟨4575518,4800654⟩,
  ⟨4575258,4800405⟩,
  ⟨4574998,4800157⟩,
  ⟨4574739,4799909⟩,
  ⟨4574480,4799660⟩,
  ⟨4574221,4799413⟩,
  ⟨4573962,4799165⟩,
  ⟨4573703,4798917⟩,
  ⟨4573445,4798669⟩,
  ⟨4573186,4798422⟩,
  ⟨4572928,4798175⟩,
  ⟨4572670,4797928⟩,
  ⟨4572411,4797681⟩,
  ⟨4572154,4797434⟩,
  ⟨4571896,4797187⟩,
  ⟨4571638,4796941⟩,
  ⟨4571381,4796694⟩,
  ⟨4571123,4796448⟩,
  ⟨4570866,4796202⟩,
  ⟨4570609,4795956⟩,
  ⟨4570352,4795710⟩
]

theorem screenB541500Block01600_01632 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01600 screenB541500Boundary01632 screenB541500Rows01600_01632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 1600 screenB541500Rows01600_01632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows01632_01664 : List CellEndpoint := [
  ⟨4570096,4795464⟩,
  ⟨4569839,4795219⟩,
  ⟨4569583,4794973⟩,
  ⟨4569326,4794728⟩,
  ⟨4569070,4794483⟩,
  ⟨4568814,4794238⟩,
  ⟨4568558,4793993⟩,
  ⟨4568302,4793748⟩,
  ⟨4568047,4793504⟩,
  ⟨4567791,4793259⟩,
  ⟨4567536,4793015⟩,
  ⟨4567281,4792771⟩,
  ⟨4567026,4792527⟩,
  ⟨4566771,4792283⟩,
  ⟨4566516,4792039⟩,
  ⟨4566262,4791795⟩,
  ⟨4566007,4791552⟩,
  ⟨4565753,4791308⟩,
  ⟨4565499,4791065⟩,
  ⟨4565245,4790822⟩,
  ⟨4564991,4790579⟩,
  ⟨4564737,4790336⟩,
  ⟨4564484,4790093⟩,
  ⟨4564230,4789851⟩,
  ⟨4563977,4789608⟩,
  ⟨4563724,4789366⟩,
  ⟨4563470,4789124⟩,
  ⟨4563218,4788882⟩,
  ⟨4562965,4788640⟩,
  ⟨4562712,4788398⟩,
  ⟨4562460,4788157⟩,
  ⟨4562207,4787915⟩
]

theorem screenB541500Block01632_01664 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01632 screenB541500Boundary01664 screenB541500Rows01632_01664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 1632 screenB541500Rows01632_01664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows01664_01696 : List CellEndpoint := [
  ⟨4561955,4787674⟩,
  ⟨4561703,4787433⟩,
  ⟨4561451,4787192⟩,
  ⟨4561199,4786951⟩,
  ⟨4560948,4786710⟩,
  ⟨4560696,4786469⟩,
  ⟨4560445,4786229⟩,
  ⟨4560193,4785988⟩,
  ⟨4559942,4785748⟩,
  ⟨4559691,4785508⟩,
  ⟨4559441,4785268⟩,
  ⟨4559190,4785028⟩,
  ⟨4558939,4784788⟩,
  ⟨4558689,4784548⟩,
  ⟨4558439,4784309⟩,
  ⟨4558188,4784070⟩,
  ⟨4557938,4783830⟩,
  ⟨4557689,4783591⟩,
  ⟨4557439,4783352⟩,
  ⟨4557189,4783114⟩,
  ⟨4556940,4782875⟩,
  ⟨4556690,4782636⟩,
  ⟨4556441,4782398⟩,
  ⟨4556192,4782159⟩,
  ⟨4555943,4781921⟩,
  ⟨4555694,4781683⟩,
  ⟨4555446,4781445⟩,
  ⟨4555197,4781208⟩,
  ⟨4554949,4780970⟩,
  ⟨4554700,4780732⟩,
  ⟨4554452,4780495⟩,
  ⟨4554204,4780258⟩
]

theorem screenB541500Block01664_01696 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01664 screenB541500Boundary01696 screenB541500Rows01664_01696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 1664 screenB541500Rows01664_01696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows01696_01728 : List CellEndpoint := [
  ⟨4553957,4780020⟩,
  ⟨4553709,4779783⟩,
  ⟨4553461,4779547⟩,
  ⟨4553214,4779310⟩,
  ⟨4552966,4779073⟩,
  ⟨4552719,4778837⟩,
  ⟨4552472,4778600⟩,
  ⟨4552225,4778364⟩,
  ⟨4551978,4778128⟩,
  ⟨4551732,4777892⟩,
  ⟨4551485,4777656⟩,
  ⟨4551239,4777420⟩,
  ⟨4550993,4777185⟩,
  ⟨4550746,4776949⟩,
  ⟨4550500,4776714⟩,
  ⟨4550255,4776479⟩,
  ⟨4550009,4776244⟩,
  ⟨4549763,4776009⟩,
  ⟨4549518,4775774⟩,
  ⟨4549272,4775539⟩,
  ⟨4549027,4775304⟩,
  ⟨4548782,4775070⟩,
  ⟨4548537,4774836⟩,
  ⟨4548292,4774601⟩,
  ⟨4548048,4774367⟩,
  ⟨4547803,4774133⟩,
  ⟨4547559,4773899⟩,
  ⟨4547314,4773666⟩,
  ⟨4547070,4773432⟩,
  ⟨4546826,4773199⟩,
  ⟨4546582,4772965⟩,
  ⟨4546338,4772732⟩
]

theorem screenB541500Block01696_01728 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01696 screenB541500Boundary01728 screenB541500Rows01696_01728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 1696 screenB541500Rows01696_01728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows01728_01760 : List CellEndpoint := [
  ⟨4546095,4772499⟩,
  ⟨4545851,4772266⟩,
  ⟨4545608,4772033⟩,
  ⟨4545365,4771801⟩,
  ⟨4545121,4771568⟩,
  ⟨4544878,4771335⟩,
  ⟨4544635,4771103⟩,
  ⟨4544393,4770871⟩,
  ⟨4544150,4770639⟩,
  ⟨4543908,4770407⟩,
  ⟨4543665,4770175⟩,
  ⟨4543423,4769943⟩,
  ⟨4543181,4769712⟩,
  ⟨4542939,4769480⟩,
  ⟨4542697,4769249⟩,
  ⟨4542455,4769017⟩,
  ⟨4542214,4768786⟩,
  ⟨4541972,4768555⟩,
  ⟨4541731,4768324⟩,
  ⟨4541490,4768094⟩,
  ⟨4541248,4767863⟩,
  ⟨4541007,4767633⟩,
  ⟨4540767,4767402⟩,
  ⟨4540526,4767172⟩,
  ⟨4540285,4766942⟩,
  ⟨4540045,4766712⟩,
  ⟨4539804,4766482⟩,
  ⟨4539564,4766252⟩,
  ⟨4539324,4766022⟩,
  ⟨4539084,4765793⟩,
  ⟨4538844,4765563⟩,
  ⟨4538605,4765334⟩
]

theorem screenB541500Block01728_01760 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01728 screenB541500Boundary01760 screenB541500Rows01728_01760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 1728 screenB541500Rows01728_01760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows01760_01792 : List CellEndpoint := [
  ⟨4538365,4765105⟩,
  ⟨4538125,4764876⟩,
  ⟨4537886,4764647⟩,
  ⟨4537647,4764418⟩,
  ⟨4537408,4764189⟩,
  ⟨4537169,4763961⟩,
  ⟨4536930,4763732⟩,
  ⟨4536691,4763504⟩,
  ⟨4536453,4763276⟩,
  ⟨4536214,4763048⟩,
  ⟨4535976,4762820⟩,
  ⟨4535737,4762592⟩,
  ⟨4535499,4762364⟩,
  ⟨4535261,4762136⟩,
  ⟨4535023,4761909⟩,
  ⟨4534786,4761681⟩,
  ⟨4534548,4761454⟩,
  ⟨4534311,4761227⟩,
  ⟨4534073,4761000⟩,
  ⟨4533836,4760773⟩,
  ⟨4533599,4760546⟩,
  ⟨4533362,4760320⟩,
  ⟨4533125,4760093⟩,
  ⟨4532888,4759867⟩,
  ⟨4532651,4759640⟩,
  ⟨4532415,4759414⟩,
  ⟨4532179,4759188⟩,
  ⟨4531942,4758962⟩,
  ⟨4531706,4758736⟩,
  ⟨4531470,4758510⟩,
  ⟨4531234,4758285⟩,
  ⟨4530998,4758059⟩
]

theorem screenB541500Block01760_01792 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01760 screenB541500Boundary01792 screenB541500Rows01760_01792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 1760 screenB541500Rows01760_01792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows01792_01824 : List CellEndpoint := [
  ⟨4530763,4757834⟩,
  ⟨4530527,4757608⟩,
  ⟨4530292,4757383⟩,
  ⟨4530056,4757158⟩,
  ⟨4529821,4756933⟩,
  ⟨4529586,4756708⟩,
  ⟨4529351,4756484⟩,
  ⟨4529116,4756259⟩,
  ⟨4528881,4756035⟩,
  ⟨4528647,4755810⟩,
  ⟨4528412,4755586⟩,
  ⟨4528178,4755362⟩,
  ⟨4527944,4755138⟩,
  ⟨4527709,4754914⟩,
  ⟨4527475,4754690⟩,
  ⟨4527242,4754466⟩,
  ⟨4527008,4754243⟩,
  ⟨4526774,4754019⟩,
  ⟨4526541,4753796⟩,
  ⟨4526307,4753573⟩,
  ⟨4526074,4753350⟩,
  ⟨4525841,4753127⟩,
  ⟨4525608,4752904⟩,
  ⟨4525375,4752681⟩,
  ⟨4525142,4752458⟩,
  ⟨4524909,4752236⟩,
  ⟨4524676,4752013⟩,
  ⟨4524444,4751791⟩,
  ⟨4524212,4751569⟩,
  ⟨4523979,4751347⟩,
  ⟨4523747,4751125⟩,
  ⟨4523515,4750903⟩
]

theorem screenB541500Block01792_01824 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01792 screenB541500Boundary01824 screenB541500Rows01792_01824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 1792 screenB541500Rows01792_01824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows01824_01856 : List CellEndpoint := [
  ⟨4523283,4750681⟩,
  ⟨4523051,4750459⟩,
  ⟨4522820,4750238⟩,
  ⟨4522588,4750016⟩,
  ⟨4522357,4749795⟩,
  ⟨4522125,4749574⟩,
  ⟨4521894,4749353⟩,
  ⟨4521663,4749132⟩,
  ⟨4521432,4748911⟩,
  ⟨4521201,4748690⟩,
  ⟨4520970,4748470⟩,
  ⟨4520740,4748249⟩,
  ⟨4520509,4748029⟩,
  ⟨4520279,4747808⟩,
  ⟨4520049,4747588⟩,
  ⟨4519818,4747368⟩,
  ⟨4519588,4747148⟩,
  ⟨4519358,4746928⟩,
  ⟨4519129,4746708⟩,
  ⟨4518899,4746489⟩,
  ⟨4518669,4746269⟩,
  ⟨4518440,4746050⟩,
  ⟨4518210,4745830⟩,
  ⟨4517981,4745611⟩,
  ⟨4517752,4745392⟩,
  ⟨4517523,4745173⟩,
  ⟨4517294,4744954⟩,
  ⟨4517065,4744735⟩,
  ⟨4516836,4744517⟩,
  ⟨4516608,4744298⟩,
  ⟨4516379,4744080⟩,
  ⟨4516151,4743861⟩
]

theorem screenB541500Block01824_01856 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01824 screenB541500Boundary01856 screenB541500Rows01824_01856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 1824 screenB541500Rows01824_01856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows01856_01888 : List CellEndpoint := [
  ⟨4515923,4743643⟩,
  ⟨4515695,4743425⟩,
  ⟨4515467,4743207⟩,
  ⟨4515239,4742989⟩,
  ⟨4515011,4742771⟩,
  ⟨4514783,4742554⟩,
  ⟨4514556,4742336⟩,
  ⟨4514328,4742118⟩,
  ⟨4514101,4741901⟩,
  ⟨4513874,4741684⟩,
  ⟨4513646,4741467⟩,
  ⟨4513419,4741250⟩,
  ⟨4513192,4741033⟩,
  ⟨4512966,4740816⟩,
  ⟨4512739,4740599⟩,
  ⟨4512512,4740382⟩,
  ⟨4512286,4740166⟩,
  ⟨4512060,4739950⟩,
  ⟨4511833,4739733⟩,
  ⟨4511607,4739517⟩,
  ⟨4511381,4739301⟩,
  ⟨4511155,4739085⟩,
  ⟨4510929,4738869⟩,
  ⟨4510704,4738653⟩,
  ⟨4510478,4738438⟩,
  ⟨4510253,4738222⟩,
  ⟨4510027,4738007⟩,
  ⟨4509802,4737791⟩,
  ⟨4509577,4737576⟩,
  ⟨4509352,4737361⟩,
  ⟨4509127,4737146⟩,
  ⟨4508902,4736931⟩
]

theorem screenB541500Block01856_01888 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01856 screenB541500Boundary01888 screenB541500Rows01856_01888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 1856 screenB541500Rows01856_01888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows01888_01920 : List CellEndpoint := [
  ⟨4508677,4736716⟩,
  ⟨4508453,4736501⟩,
  ⟨4508228,4736287⟩,
  ⟨4508004,4736072⟩,
  ⟨4507780,4735858⟩,
  ⟨4507555,4735644⟩,
  ⟨4507331,4735429⟩,
  ⟨4507107,4735215⟩,
  ⟨4506883,4735001⟩,
  ⟨4506660,4734787⟩,
  ⟨4506436,4734574⟩,
  ⟨4506213,4734360⟩,
  ⟨4505989,4734146⟩,
  ⟨4505766,4733933⟩,
  ⟨4505543,4733719⟩,
  ⟨4505320,4733506⟩,
  ⟨4505097,4733293⟩,
  ⟨4504874,4733080⟩,
  ⟨4504651,4732867⟩,
  ⟨4504428,4732654⟩,
  ⟨4504206,4732441⟩,
  ⟨4503983,4732229⟩,
  ⟨4503761,4732016⟩,
  ⟨4503539,4731804⟩,
  ⟨4503316,4731591⟩,
  ⟨4503094,4731379⟩,
  ⟨4502872,4731167⟩,
  ⟨4502651,4730955⟩,
  ⟨4502429,4730743⟩,
  ⟨4502207,4730531⟩,
  ⟨4501986,4730319⟩,
  ⟨4501764,4730108⟩
]

theorem screenB541500Block01888_01920 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01888 screenB541500Boundary01920 screenB541500Rows01888_01920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 1888 screenB541500Rows01888_01920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows01920_01952 : List CellEndpoint := [
  ⟨4501543,4729896⟩,
  ⟨4501322,4729685⟩,
  ⟨4501101,4729474⟩,
  ⟨4500880,4729262⟩,
  ⟨4500659,4729051⟩,
  ⟨4500438,4728840⟩,
  ⟨4500218,4728629⟩,
  ⟨4499997,4728418⟩,
  ⟨4499777,4728208⟩,
  ⟨4499556,4727997⟩,
  ⟨4499336,4727787⟩,
  ⟨4499116,4727576⟩,
  ⟨4498896,4727366⟩,
  ⟨4498676,4727156⟩,
  ⟨4498456,4726945⟩,
  ⟨4498236,4726735⟩,
  ⟨4498017,4726526⟩,
  ⟨4497797,4726316⟩,
  ⟨4497578,4726106⟩,
  ⟨4497358,4725896⟩,
  ⟨4497139,4725687⟩,
  ⟨4496920,4725477⟩,
  ⟨4496701,4725268⟩,
  ⟨4496482,4725059⟩,
  ⟨4496263,4724850⟩,
  ⟨4496045,4724641⟩,
  ⟨4495826,4724432⟩,
  ⟨4495608,4724223⟩,
  ⟨4495389,4724014⟩,
  ⟨4495171,4723806⟩,
  ⟨4494953,4723597⟩,
  ⟨4494735,4723389⟩
]

theorem screenB541500Block01920_01952 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01920 screenB541500Boundary01952 screenB541500Rows01920_01952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 1920 screenB541500Rows01920_01952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows01952_01984 : List CellEndpoint := [
  ⟨4494517,4723180⟩,
  ⟨4494299,4722972⟩,
  ⟨4494081,4722764⟩,
  ⟨4493863,4722556⟩,
  ⟨4493646,4722348⟩,
  ⟨4493428,4722140⟩,
  ⟨4493211,4721932⟩,
  ⟨4492994,4721725⟩,
  ⟨4492776,4721517⟩,
  ⟨4492559,4721310⟩,
  ⟨4492342,4721102⟩,
  ⟨4492126,4720895⟩,
  ⟨4491909,4720688⟩,
  ⟨4491692,4720481⟩,
  ⟨4491476,4720274⟩,
  ⟨4491259,4720067⟩,
  ⟨4491043,4719860⟩,
  ⟨4490826,4719654⟩,
  ⟨4490610,4719447⟩,
  ⟨4490394,4719241⟩,
  ⟨4490178,4719034⟩,
  ⟨4489962,4718828⟩,
  ⟨4489747,4718622⟩,
  ⟨4489531,4718416⟩,
  ⟨4489315,4718210⟩,
  ⟨4489100,4718004⟩,
  ⟨4488885,4717798⟩,
  ⟨4488669,4717592⟩,
  ⟨4488454,4717387⟩,
  ⟨4488239,4717181⟩,
  ⟨4488024,4716976⟩,
  ⟨4487809,4716770⟩
]

theorem screenB541500Block01952_01984 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01952 screenB541500Boundary01984 screenB541500Rows01952_01984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 1952 screenB541500Rows01952_01984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows01984_02016 : List CellEndpoint := [
  ⟨4487594,4716565⟩,
  ⟨4487380,4716360⟩,
  ⟨4487165,4716155⟩,
  ⟨4486951,4715950⟩,
  ⟨4486736,4715745⟩,
  ⟨4486522,4715540⟩,
  ⟨4486308,4715336⟩,
  ⟨4486094,4715131⟩,
  ⟨4485880,4714926⟩,
  ⟨4485666,4714722⟩,
  ⟨4485452,4714518⟩,
  ⟨4485239,4714314⟩,
  ⟨4485025,4714110⟩,
  ⟨4484811,4713905⟩,
  ⟨4484598,4713702⟩,
  ⟨4484385,4713498⟩,
  ⟨4484172,4713294⟩,
  ⟨4483958,4713090⟩,
  ⟨4483745,4712887⟩,
  ⟨4483532,4712683⟩,
  ⟨4483320,4712480⟩,
  ⟨4483107,4712277⟩,
  ⟨4482894,4712074⟩,
  ⟨4482682,4711871⟩,
  ⟨4482469,4711668⟩,
  ⟨4482257,4711465⟩,
  ⟨4482045,4711262⟩,
  ⟨4481833,4711059⟩,
  ⟨4481621,4710857⟩,
  ⟨4481409,4710654⟩,
  ⟨4481197,4710452⟩,
  ⟨4480985,4710249⟩
]

theorem screenB541500Block01984_02016 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01984 screenB541500Boundary02016 screenB541500Rows01984_02016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 1984 screenB541500Rows01984_02016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows02016_02048 : List CellEndpoint := [
  ⟨4480773,4710047⟩,
  ⟨4480562,4709845⟩,
  ⟨4480350,4709643⟩,
  ⟨4480139,4709441⟩,
  ⟨4479928,4709239⟩,
  ⟨4479717,4709037⟩,
  ⟨4479506,4708836⟩,
  ⟨4479295,4708634⟩,
  ⟨4479084,4708432⟩,
  ⟨4478873,4708231⟩,
  ⟨4478662,4708030⟩,
  ⟨4478452,4707828⟩,
  ⟨4478241,4707627⟩,
  ⟨4478031,4707426⟩,
  ⟨4477820,4707225⟩,
  ⟨4477610,4707024⟩,
  ⟨4477400,4706824⟩,
  ⟨4477190,4706623⟩,
  ⟨4476980,4706422⟩,
  ⟨4476770,4706222⟩,
  ⟨4476560,4706022⟩,
  ⟨4476351,4705821⟩,
  ⟨4476141,4705621⟩,
  ⟨4475932,4705421⟩,
  ⟨4475722,4705221⟩,
  ⟨4475513,4705021⟩,
  ⟨4475304,4704821⟩,
  ⟨4475095,4704621⟩,
  ⟨4474886,4704421⟩,
  ⟨4474677,4704222⟩,
  ⟨4474468,4704022⟩,
  ⟨4474259,4703823⟩
]

theorem screenB541500Block02016_02048 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02016 screenB541500Boundary02048 screenB541500Rows02016_02048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 2016 screenB541500Rows02016_02048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows01024_01088 : List CellEndpoint := screenB541500Rows01024_01056++screenB541500Rows01056_01088
theorem screenB541500Block01024_01088 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01024 screenB541500Boundary01088 screenB541500Rows01024_01088 :=
  screenB541500Block01024_01056.append screenB541500Block01056_01088

def screenB541500Rows01088_01152 : List CellEndpoint := screenB541500Rows01088_01120++screenB541500Rows01120_01152
theorem screenB541500Block01088_01152 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01088 screenB541500Boundary01152 screenB541500Rows01088_01152 :=
  screenB541500Block01088_01120.append screenB541500Block01120_01152

def screenB541500Rows01024_01152 : List CellEndpoint := screenB541500Rows01024_01088++screenB541500Rows01088_01152
theorem screenB541500Block01024_01152 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01024 screenB541500Boundary01152 screenB541500Rows01024_01152 :=
  screenB541500Block01024_01088.append screenB541500Block01088_01152

def screenB541500Rows01152_01216 : List CellEndpoint := screenB541500Rows01152_01184++screenB541500Rows01184_01216
theorem screenB541500Block01152_01216 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01152 screenB541500Boundary01216 screenB541500Rows01152_01216 :=
  screenB541500Block01152_01184.append screenB541500Block01184_01216

def screenB541500Rows01216_01280 : List CellEndpoint := screenB541500Rows01216_01248++screenB541500Rows01248_01280
theorem screenB541500Block01216_01280 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01216 screenB541500Boundary01280 screenB541500Rows01216_01280 :=
  screenB541500Block01216_01248.append screenB541500Block01248_01280

def screenB541500Rows01152_01280 : List CellEndpoint := screenB541500Rows01152_01216++screenB541500Rows01216_01280
theorem screenB541500Block01152_01280 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01152 screenB541500Boundary01280 screenB541500Rows01152_01280 :=
  screenB541500Block01152_01216.append screenB541500Block01216_01280

def screenB541500Rows01024_01280 : List CellEndpoint := screenB541500Rows01024_01152++screenB541500Rows01152_01280
theorem screenB541500Block01024_01280 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01024 screenB541500Boundary01280 screenB541500Rows01024_01280 :=
  screenB541500Block01024_01152.append screenB541500Block01152_01280

def screenB541500Rows01280_01344 : List CellEndpoint := screenB541500Rows01280_01312++screenB541500Rows01312_01344
theorem screenB541500Block01280_01344 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01280 screenB541500Boundary01344 screenB541500Rows01280_01344 :=
  screenB541500Block01280_01312.append screenB541500Block01312_01344

def screenB541500Rows01344_01408 : List CellEndpoint := screenB541500Rows01344_01376++screenB541500Rows01376_01408
theorem screenB541500Block01344_01408 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01344 screenB541500Boundary01408 screenB541500Rows01344_01408 :=
  screenB541500Block01344_01376.append screenB541500Block01376_01408

def screenB541500Rows01280_01408 : List CellEndpoint := screenB541500Rows01280_01344++screenB541500Rows01344_01408
theorem screenB541500Block01280_01408 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01280 screenB541500Boundary01408 screenB541500Rows01280_01408 :=
  screenB541500Block01280_01344.append screenB541500Block01344_01408

def screenB541500Rows01408_01472 : List CellEndpoint := screenB541500Rows01408_01440++screenB541500Rows01440_01472
theorem screenB541500Block01408_01472 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01408 screenB541500Boundary01472 screenB541500Rows01408_01472 :=
  screenB541500Block01408_01440.append screenB541500Block01440_01472

def screenB541500Rows01472_01536 : List CellEndpoint := screenB541500Rows01472_01504++screenB541500Rows01504_01536
theorem screenB541500Block01472_01536 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01472 screenB541500Boundary01536 screenB541500Rows01472_01536 :=
  screenB541500Block01472_01504.append screenB541500Block01504_01536

def screenB541500Rows01408_01536 : List CellEndpoint := screenB541500Rows01408_01472++screenB541500Rows01472_01536
theorem screenB541500Block01408_01536 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01408 screenB541500Boundary01536 screenB541500Rows01408_01536 :=
  screenB541500Block01408_01472.append screenB541500Block01472_01536

def screenB541500Rows01280_01536 : List CellEndpoint := screenB541500Rows01280_01408++screenB541500Rows01408_01536
theorem screenB541500Block01280_01536 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01280 screenB541500Boundary01536 screenB541500Rows01280_01536 :=
  screenB541500Block01280_01408.append screenB541500Block01408_01536

def screenB541500Rows01024_01536 : List CellEndpoint := screenB541500Rows01024_01280++screenB541500Rows01280_01536
theorem screenB541500Block01024_01536 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01024 screenB541500Boundary01536 screenB541500Rows01024_01536 :=
  screenB541500Block01024_01280.append screenB541500Block01280_01536

def screenB541500Rows01536_01600 : List CellEndpoint := screenB541500Rows01536_01568++screenB541500Rows01568_01600
theorem screenB541500Block01536_01600 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01536 screenB541500Boundary01600 screenB541500Rows01536_01600 :=
  screenB541500Block01536_01568.append screenB541500Block01568_01600

def screenB541500Rows01600_01664 : List CellEndpoint := screenB541500Rows01600_01632++screenB541500Rows01632_01664
theorem screenB541500Block01600_01664 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01600 screenB541500Boundary01664 screenB541500Rows01600_01664 :=
  screenB541500Block01600_01632.append screenB541500Block01632_01664

def screenB541500Rows01536_01664 : List CellEndpoint := screenB541500Rows01536_01600++screenB541500Rows01600_01664
theorem screenB541500Block01536_01664 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01536 screenB541500Boundary01664 screenB541500Rows01536_01664 :=
  screenB541500Block01536_01600.append screenB541500Block01600_01664

def screenB541500Rows01664_01728 : List CellEndpoint := screenB541500Rows01664_01696++screenB541500Rows01696_01728
theorem screenB541500Block01664_01728 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01664 screenB541500Boundary01728 screenB541500Rows01664_01728 :=
  screenB541500Block01664_01696.append screenB541500Block01696_01728

def screenB541500Rows01728_01792 : List CellEndpoint := screenB541500Rows01728_01760++screenB541500Rows01760_01792
theorem screenB541500Block01728_01792 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01728 screenB541500Boundary01792 screenB541500Rows01728_01792 :=
  screenB541500Block01728_01760.append screenB541500Block01760_01792

def screenB541500Rows01664_01792 : List CellEndpoint := screenB541500Rows01664_01728++screenB541500Rows01728_01792
theorem screenB541500Block01664_01792 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01664 screenB541500Boundary01792 screenB541500Rows01664_01792 :=
  screenB541500Block01664_01728.append screenB541500Block01728_01792

def screenB541500Rows01536_01792 : List CellEndpoint := screenB541500Rows01536_01664++screenB541500Rows01664_01792
theorem screenB541500Block01536_01792 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01536 screenB541500Boundary01792 screenB541500Rows01536_01792 :=
  screenB541500Block01536_01664.append screenB541500Block01664_01792

def screenB541500Rows01792_01856 : List CellEndpoint := screenB541500Rows01792_01824++screenB541500Rows01824_01856
theorem screenB541500Block01792_01856 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01792 screenB541500Boundary01856 screenB541500Rows01792_01856 :=
  screenB541500Block01792_01824.append screenB541500Block01824_01856

def screenB541500Rows01856_01920 : List CellEndpoint := screenB541500Rows01856_01888++screenB541500Rows01888_01920
theorem screenB541500Block01856_01920 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01856 screenB541500Boundary01920 screenB541500Rows01856_01920 :=
  screenB541500Block01856_01888.append screenB541500Block01888_01920

def screenB541500Rows01792_01920 : List CellEndpoint := screenB541500Rows01792_01856++screenB541500Rows01856_01920
theorem screenB541500Block01792_01920 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01792 screenB541500Boundary01920 screenB541500Rows01792_01920 :=
  screenB541500Block01792_01856.append screenB541500Block01856_01920

def screenB541500Rows01920_01984 : List CellEndpoint := screenB541500Rows01920_01952++screenB541500Rows01952_01984
theorem screenB541500Block01920_01984 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01920 screenB541500Boundary01984 screenB541500Rows01920_01984 :=
  screenB541500Block01920_01952.append screenB541500Block01952_01984

def screenB541500Rows01984_02048 : List CellEndpoint := screenB541500Rows01984_02016++screenB541500Rows02016_02048
theorem screenB541500Block01984_02048 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01984 screenB541500Boundary02048 screenB541500Rows01984_02048 :=
  screenB541500Block01984_02016.append screenB541500Block02016_02048

def screenB541500Rows01920_02048 : List CellEndpoint := screenB541500Rows01920_01984++screenB541500Rows01984_02048
theorem screenB541500Block01920_02048 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01920 screenB541500Boundary02048 screenB541500Rows01920_02048 :=
  screenB541500Block01920_01984.append screenB541500Block01984_02048

def screenB541500Rows01792_02048 : List CellEndpoint := screenB541500Rows01792_01920++screenB541500Rows01920_02048
theorem screenB541500Block01792_02048 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01792 screenB541500Boundary02048 screenB541500Rows01792_02048 :=
  screenB541500Block01792_01920.append screenB541500Block01920_02048

def screenB541500Rows01536_02048 : List CellEndpoint := screenB541500Rows01536_01792++screenB541500Rows01792_02048
theorem screenB541500Block01536_02048 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01536 screenB541500Boundary02048 screenB541500Rows01536_02048 :=
  screenB541500Block01536_01792.append screenB541500Block01792_02048

def screenB541500Rows01024_02048 : List CellEndpoint := screenB541500Rows01024_01536++screenB541500Rows01536_02048
theorem screenB541500Block01024_02048 : GridCertificateBlock screenB541500Parameters screenB541500Boundary01024 screenB541500Boundary02048 screenB541500Rows01024_02048 :=
  screenB541500Block01024_01536.append screenB541500Block01536_02048

end V8.RealModel.ScreenGrid
