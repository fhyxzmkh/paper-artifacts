import V8Math.ScreenB558500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB558500Rows02048_02080 : List CellEndpoint := [
  ⟨4480695,4709969⟩,
  ⟨4480487,4709770⟩,
  ⟨4480279,4709571⟩,
  ⟨4480070,4709372⟩,
  ⟨4479863,4709174⟩,
  ⟨4479655,4708975⟩,
  ⟨4479447,4708776⟩,
  ⟨4479239,4708578⟩,
  ⟨4479031,4708380⟩,
  ⟨4478824,4708181⟩,
  ⟨4478617,4707983⟩,
  ⟨4478409,4707785⟩,
  ⟨4478202,4707587⟩,
  ⟨4477995,4707389⟩,
  ⟨4477788,4707191⟩,
  ⟨4477581,4706993⟩,
  ⟨4477374,4706796⟩,
  ⟨4477167,4706598⟩,
  ⟨4476960,4706401⟩,
  ⟨4476754,4706203⟩,
  ⟨4476547,4706006⟩,
  ⟨4476341,4705809⟩,
  ⟨4476135,4705612⟩,
  ⟨4475928,4705415⟩,
  ⟨4475722,4705218⟩,
  ⟨4475516,4705021⟩,
  ⟨4475310,4704824⟩,
  ⟨4475104,4704627⟩,
  ⟨4474898,4704431⟩,
  ⟨4474693,4704234⟩,
  ⟨4474487,4704038⟩,
  ⟨4474282,4703841⟩
]

theorem screenB558500Block02048_02080 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02048 screenB558500Boundary02080 screenB558500Rows02048_02080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 2048 screenB558500Rows02048_02080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows02080_02112 : List CellEndpoint := [
  ⟨4474076,4703645⟩,
  ⟨4473871,4703449⟩,
  ⟨4473666,4703253⟩,
  ⟨4473460,4703057⟩,
  ⟨4473255,4702861⟩,
  ⟨4473050,4702665⟩,
  ⟨4472845,4702469⟩,
  ⟨4472641,4702274⟩,
  ⟨4472436,4702078⟩,
  ⟨4472231,4701883⟩,
  ⟨4472027,4701687⟩,
  ⟨4471822,4701492⟩,
  ⟨4471618,4701297⟩,
  ⟨4471414,4701102⟩,
  ⟨4471210,4700907⟩,
  ⟨4471005,4700712⟩,
  ⟨4470801,4700517⟩,
  ⟨4470598,4700322⟩,
  ⟨4470394,4700127⟩,
  ⟨4470190,4699933⟩,
  ⟨4469986,4699738⟩,
  ⟨4469783,4699544⟩,
  ⟨4469579,4699349⟩,
  ⟨4469376,4699155⟩,
  ⟨4469173,4698961⟩,
  ⟨4468969,4698767⟩,
  ⟨4468766,4698573⟩,
  ⟨4468563,4698379⟩,
  ⟨4468360,4698185⟩,
  ⟨4468158,4697991⟩,
  ⟨4467955,4697797⟩,
  ⟨4467752,4697604⟩
]

theorem screenB558500Block02080_02112 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02080 screenB558500Boundary02112 screenB558500Rows02080_02112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 2080 screenB558500Rows02080_02112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows02112_02144 : List CellEndpoint := [
  ⟨4467550,4697410⟩,
  ⟨4467347,4697217⟩,
  ⟨4467145,4697023⟩,
  ⟨4466942,4696830⟩,
  ⟨4466740,4696637⟩,
  ⟨4466538,4696444⟩,
  ⟨4466336,4696251⟩,
  ⟨4466134,4696058⟩,
  ⟨4465932,4695865⟩,
  ⟨4465730,4695672⟩,
  ⟨4465528,4695479⟩,
  ⟨4465327,4695287⟩,
  ⟨4465125,4695094⟩,
  ⟨4464924,4694902⟩,
  ⟨4464722,4694710⟩,
  ⟨4464521,4694517⟩,
  ⟨4464320,4694325⟩,
  ⟨4464119,4694133⟩,
  ⟨4463918,4693941⟩,
  ⟨4463717,4693749⟩,
  ⟨4463516,4693557⟩,
  ⟨4463315,4693365⟩,
  ⟨4463115,4693174⟩,
  ⟨4462914,4692982⟩,
  ⟨4462713,4692791⟩,
  ⟨4462513,4692599⟩,
  ⟨4462313,4692408⟩,
  ⟨4462112,4692217⟩,
  ⟨4461912,4692025⟩,
  ⟨4461712,4691834⟩,
  ⟨4461512,4691643⟩,
  ⟨4461312,4691452⟩
]

theorem screenB558500Block02112_02144 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02112 screenB558500Boundary02144 screenB558500Rows02112_02144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 2112 screenB558500Rows02112_02144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows02144_02176 : List CellEndpoint := [
  ⟨4461112,4691261⟩,
  ⟨4460913,4691071⟩,
  ⟨4460713,4690880⟩,
  ⟨4460513,4690689⟩,
  ⟨4460314,4690499⟩,
  ⟨4460115,4690308⟩,
  ⟨4459915,4690118⟩,
  ⟨4459716,4689928⟩,
  ⟨4459517,4689737⟩,
  ⟨4459318,4689547⟩,
  ⟨4459119,4689357⟩,
  ⟨4458920,4689167⟩,
  ⟨4458721,4688977⟩,
  ⟨4458522,4688787⟩,
  ⟨4458324,4688598⟩,
  ⟨4458125,4688408⟩,
  ⟨4457927,4688219⟩,
  ⟨4457728,4688029⟩,
  ⟨4457530,4687840⟩,
  ⟨4457332,4687650⟩,
  ⟨4457134,4687461⟩,
  ⟨4456935,4687272⟩,
  ⟨4456737,4687083⟩,
  ⟨4456540,4686894⟩,
  ⟨4456342,4686705⟩,
  ⟨4456144,4686516⟩,
  ⟨4455946,4686327⟩,
  ⟨4455749,4686139⟩,
  ⟨4455551,4685950⟩,
  ⟨4455354,4685761⟩,
  ⟨4455157,4685573⟩,
  ⟨4454959,4685385⟩
]

theorem screenB558500Block02144_02176 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02144 screenB558500Boundary02176 screenB558500Rows02144_02176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 2144 screenB558500Rows02144_02176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows02176_02208 : List CellEndpoint := [
  ⟨4454762,4685196⟩,
  ⟨4454565,4685008⟩,
  ⟨4454368,4684820⟩,
  ⟨4454171,4684632⟩,
  ⟨4453974,4684444⟩,
  ⟨4453778,4684256⟩,
  ⟨4453581,4684068⟩,
  ⟨4453384,4683881⟩,
  ⟨4453188,4683693⟩,
  ⟨4452992,4683505⟩,
  ⟨4452795,4683318⟩,
  ⟨4452599,4683130⟩,
  ⟨4452403,4682943⟩,
  ⟨4452207,4682756⟩,
  ⟨4452011,4682569⟩,
  ⟨4451815,4682382⟩,
  ⟨4451619,4682195⟩,
  ⟨4451423,4682008⟩,
  ⟨4451228,4681821⟩,
  ⟨4451032,4681634⟩,
  ⟨4450836,4681447⟩,
  ⟨4450641,4681261⟩,
  ⟨4450446,4681074⟩,
  ⟨4450250,4680888⟩,
  ⟨4450055,4680701⟩,
  ⟨4449860,4680515⟩,
  ⟨4449665,4680329⟩,
  ⟨4449470,4680143⟩,
  ⟨4449275,4679956⟩,
  ⟨4449080,4679770⟩,
  ⟨4448886,4679585⟩,
  ⟨4448691,4679399⟩
]

theorem screenB558500Block02176_02208 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02176 screenB558500Boundary02208 screenB558500Rows02176_02208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 2176 screenB558500Rows02176_02208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows02208_02240 : List CellEndpoint := [
  ⟨4448497,4679213⟩,
  ⟨4448302,4679027⟩,
  ⟨4448108,4678842⟩,
  ⟨4447913,4678656⟩,
  ⟨4447719,4678471⟩,
  ⟨4447525,4678285⟩,
  ⟨4447331,4678100⟩,
  ⟨4447137,4677915⟩,
  ⟨4446943,4677729⟩,
  ⟨4446749,4677544⟩,
  ⟨4446556,4677359⟩,
  ⟨4446362,4677174⟩,
  ⟨4446168,4676990⟩,
  ⟨4445975,4676805⟩,
  ⟨4445781,4676620⟩,
  ⟨4445588,4676435⟩,
  ⟨4445395,4676251⟩,
  ⟨4445202,4676066⟩,
  ⟨4445008,4675882⟩,
  ⟨4444815,4675698⟩,
  ⟨4444622,4675514⟩,
  ⟨4444430,4675329⟩,
  ⟨4444237,4675145⟩,
  ⟨4444044,4674961⟩,
  ⟨4443851,4674777⟩,
  ⟨4443659,4674593⟩,
  ⟨4443466,4674410⟩,
  ⟨4443274,4674226⟩,
  ⟨4443082,4674042⟩,
  ⟨4442889,4673859⟩,
  ⟨4442697,4673675⟩,
  ⟨4442505,4673492⟩
]

theorem screenB558500Block02208_02240 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02208 screenB558500Boundary02240 screenB558500Rows02208_02240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 2208 screenB558500Rows02208_02240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows02240_02272 : List CellEndpoint := [
  ⟨4442313,4673309⟩,
  ⟨4442121,4673125⟩,
  ⟨4441929,4672942⟩,
  ⟨4441738,4672759⟩,
  ⟨4441546,4672576⟩,
  ⟨4441354,4672393⟩,
  ⟨4441163,4672210⟩,
  ⟨4440971,4672027⟩,
  ⟨4440780,4671845⟩,
  ⟨4440589,4671662⟩,
  ⟨4440397,4671479⟩,
  ⟨4440206,4671297⟩,
  ⟨4440015,4671114⟩,
  ⟨4439824,4670932⟩,
  ⟨4439633,4670750⟩,
  ⟨4439442,4670568⟩,
  ⟨4439252,4670385⟩,
  ⟨4439061,4670203⟩,
  ⟨4438870,4670021⟩,
  ⟨4438680,4669839⟩,
  ⟨4438489,4669658⟩,
  ⟨4438299,4669476⟩,
  ⟨4438109,4669294⟩,
  ⟨4437918,4669112⟩,
  ⟨4437728,4668931⟩,
  ⟨4437538,4668749⟩,
  ⟨4437348,4668568⟩,
  ⟨4437158,4668387⟩,
  ⟨4436968,4668205⟩,
  ⟨4436779,4668024⟩,
  ⟨4436589,4667843⟩,
  ⟨4436399,4667662⟩
]

theorem screenB558500Block02240_02272 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02240 screenB558500Boundary02272 screenB558500Rows02240_02272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 2240 screenB558500Rows02240_02272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows02272_02304 : List CellEndpoint := [
  ⟨4436210,4667481⟩,
  ⟨4436020,4667300⟩,
  ⟨4435831,4667119⟩,
  ⟨4435641,4666939⟩,
  ⟨4435452,4666758⟩,
  ⟨4435263,4666577⟩,
  ⟨4435074,4666397⟩,
  ⟨4434885,4666217⟩,
  ⟨4434696,4666036⟩,
  ⟨4434507,4665856⟩,
  ⟨4434318,4665676⟩,
  ⟨4434130,4665495⟩,
  ⟨4433941,4665315⟩,
  ⟨4433752,4665135⟩,
  ⟨4433564,4664955⟩,
  ⟨4433376,4664776⟩,
  ⟨4433187,4664596⟩,
  ⟨4432999,4664416⟩,
  ⟨4432811,4664236⟩,
  ⟨4432623,4664057⟩,
  ⟨4432435,4663877⟩,
  ⟨4432247,4663698⟩,
  ⟨4432059,4663518⟩,
  ⟨4431871,4663339⟩,
  ⟨4431683,4663160⟩,
  ⟨4431496,4662981⟩,
  ⟨4431308,4662802⟩,
  ⟨4431120,4662623⟩,
  ⟨4430933,4662444⟩,
  ⟨4430746,4662265⟩,
  ⟨4430558,4662086⟩,
  ⟨4430371,4661907⟩
]

theorem screenB558500Block02272_02304 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02272 screenB558500Boundary02304 screenB558500Rows02272_02304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 2272 screenB558500Rows02272_02304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows02304_02336 : List CellEndpoint := [
  ⟨4430184,4661729⟩,
  ⟨4429997,4661550⟩,
  ⟨4429810,4661372⟩,
  ⟨4429623,4661193⟩,
  ⟨4429436,4661015⟩,
  ⟨4429249,4660837⟩,
  ⟨4429063,4660658⟩,
  ⟨4428876,4660480⟩,
  ⟨4428689,4660302⟩,
  ⟨4428503,4660124⟩,
  ⟨4428317,4659946⟩,
  ⟨4428130,4659768⟩,
  ⟨4427944,4659590⟩,
  ⟨4427758,4659413⟩,
  ⟨4427572,4659235⟩,
  ⟨4427386,4659058⟩,
  ⟨4427200,4658880⟩,
  ⟨4427014,4658703⟩,
  ⟨4426828,4658525⟩,
  ⟨4426642,4658348⟩,
  ⟨4426456,4658171⟩,
  ⟨4426271,4657993⟩,
  ⟨4426085,4657816⟩,
  ⟨4425900,4657639⟩,
  ⟨4425714,4657462⟩,
  ⟨4425529,4657285⟩,
  ⟨4425344,4657109⟩,
  ⟨4425159,4656932⟩,
  ⟨4424974,4656755⟩,
  ⟨4424789,4656579⟩,
  ⟨4424604,4656402⟩,
  ⟨4424419,4656226⟩
]

theorem screenB558500Block02304_02336 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02304 screenB558500Boundary02336 screenB558500Rows02304_02336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 2304 screenB558500Rows02304_02336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows02336_02368 : List CellEndpoint := [
  ⟨4424234,4656049⟩,
  ⟨4424049,4655873⟩,
  ⟨4423865,4655697⟩,
  ⟨4423680,4655520⟩,
  ⟨4423495,4655344⟩,
  ⟨4423311,4655168⟩,
  ⟨4423127,4654992⟩,
  ⟨4422942,4654816⟩,
  ⟨4422758,4654640⟩,
  ⟨4422574,4654465⟩,
  ⟨4422390,4654289⟩,
  ⟨4422206,4654113⟩,
  ⟨4422022,4653938⟩,
  ⟨4421838,4653762⟩,
  ⟨4421654,4653587⟩,
  ⟨4421470,4653411⟩,
  ⟨4421287,4653236⟩,
  ⟨4421103,4653061⟩,
  ⟨4420920,4652886⟩,
  ⟨4420736,4652711⟩,
  ⟨4420553,4652536⟩,
  ⟨4420369,4652361⟩,
  ⟨4420186,4652186⟩,
  ⟨4420003,4652011⟩,
  ⟨4419820,4651836⟩,
  ⟨4419637,4651662⟩,
  ⟨4419454,4651487⟩,
  ⟨4419271,4651312⟩,
  ⟨4419088,4651138⟩,
  ⟨4418905,4650964⟩,
  ⟨4418723,4650789⟩,
  ⟨4418540,4650615⟩
]

theorem screenB558500Block02336_02368 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02336 screenB558500Boundary02368 screenB558500Rows02336_02368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 2336 screenB558500Rows02336_02368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows02368_02400 : List CellEndpoint := [
  ⟨4418358,4650441⟩,
  ⟨4418175,4650267⟩,
  ⟨4417993,4650092⟩,
  ⟨4417810,4649918⟩,
  ⟨4417628,4649745⟩,
  ⟨4417446,4649571⟩,
  ⟨4417264,4649397⟩,
  ⟨4417082,4649223⟩,
  ⟨4416900,4649049⟩,
  ⟨4416718,4648876⟩,
  ⟨4416536,4648702⟩,
  ⟨4416354,4648529⟩,
  ⟨4416173,4648355⟩,
  ⟨4415991,4648182⟩,
  ⟨4415809,4648009⟩,
  ⟨4415628,4647836⟩,
  ⟨4415447,4647662⟩,
  ⟨4415265,4647489⟩,
  ⟨4415084,4647316⟩,
  ⟨4414903,4647143⟩,
  ⟨4414722,4646971⟩,
  ⟨4414540,4646798⟩,
  ⟨4414359,4646625⟩,
  ⟨4414178,4646452⟩,
  ⟨4413998,4646280⟩,
  ⟨4413817,4646107⟩,
  ⟨4413636,4645935⟩,
  ⟨4413455,4645762⟩,
  ⟨4413275,4645590⟩,
  ⟨4413094,4645418⟩,
  ⟨4412914,4645246⟩,
  ⟨4412733,4645073⟩
]

theorem screenB558500Block02368_02400 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02368 screenB558500Boundary02400 screenB558500Rows02368_02400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 2368 screenB558500Rows02368_02400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows02400_02432 : List CellEndpoint := [
  ⟨4412553,4644901⟩,
  ⟨4412373,4644729⟩,
  ⟨4412193,4644557⟩,
  ⟨4412013,4644385⟩,
  ⟨4411833,4644214⟩,
  ⟨4411653,4644042⟩,
  ⟨4411473,4643870⟩,
  ⟨4411293,4643699⟩,
  ⟨4411113,4643527⟩,
  ⟨4410933,4643356⟩,
  ⟨4410754,4643184⟩,
  ⟨4410574,4643013⟩,
  ⟨4410395,4642842⟩,
  ⟨4410215,4642670⟩,
  ⟨4410036,4642499⟩,
  ⟨4409856,4642328⟩,
  ⟨4409677,4642157⟩,
  ⟨4409498,4641986⟩,
  ⟨4409319,4641815⟩,
  ⟨4409140,4641644⟩,
  ⟨4408961,4641474⟩,
  ⟨4408782,4641303⟩,
  ⟨4408603,4641132⟩,
  ⟨4408424,4640962⟩,
  ⟨4408246,4640791⟩,
  ⟨4408067,4640621⟩,
  ⟨4407889,4640450⟩,
  ⟨4407710,4640280⟩,
  ⟨4407532,4640110⟩,
  ⟨4407353,4639940⟩,
  ⟨4407175,4639769⟩,
  ⟨4406997,4639599⟩
]

theorem screenB558500Block02400_02432 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02400 screenB558500Boundary02432 screenB558500Rows02400_02432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 2400 screenB558500Rows02400_02432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows02432_02464 : List CellEndpoint := [
  ⟨4406819,4639429⟩,
  ⟨4406641,4639259⟩,
  ⟨4406462,4639090⟩,
  ⟨4406285,4638920⟩,
  ⟨4406107,4638750⟩,
  ⟨4405929,4638580⟩,
  ⟨4405751,4638411⟩,
  ⟨4405573,4638241⟩,
  ⟨4405396,4638072⟩,
  ⟨4405218,4637902⟩,
  ⟨4405041,4637733⟩,
  ⟨4404863,4637564⟩,
  ⟨4404686,4637394⟩,
  ⟨4404509,4637225⟩,
  ⟨4404331,4637056⟩,
  ⟨4404154,4636887⟩,
  ⟨4403977,4636718⟩,
  ⟨4403800,4636549⟩,
  ⟨4403623,4636380⟩,
  ⟨4403446,4636212⟩,
  ⟨4403269,4636043⟩,
  ⟨4403093,4635874⟩,
  ⟨4402916,4635706⟩,
  ⟨4402739,4635537⟩,
  ⟨4402563,4635369⟩,
  ⟨4402386,4635200⟩,
  ⟨4402210,4635032⟩,
  ⟨4402033,4634863⟩,
  ⟨4401857,4634695⟩,
  ⟨4401681,4634527⟩,
  ⟨4401505,4634359⟩,
  ⟨4401328,4634191⟩
]

theorem screenB558500Block02432_02464 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02432 screenB558500Boundary02464 screenB558500Rows02432_02464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 2432 screenB558500Rows02432_02464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows02464_02496 : List CellEndpoint := [
  ⟨4401152,4634023⟩,
  ⟨4400976,4633855⟩,
  ⟨4400800,4633687⟩,
  ⟨4400625,4633519⟩,
  ⟨4400449,4633352⟩,
  ⟨4400273,4633184⟩,
  ⟨4400097,4633017⟩,
  ⟨4399922,4632849⟩,
  ⟨4399746,4632682⟩,
  ⟨4399571,4632514⟩,
  ⟨4399395,4632347⟩,
  ⟨4399220,4632179⟩,
  ⟨4399045,4632012⟩,
  ⟨4398869,4631845⟩,
  ⟨4398694,4631678⟩,
  ⟨4398519,4631511⟩,
  ⟨4398344,4631344⟩,
  ⟨4398169,4631177⟩,
  ⟨4397994,4631010⟩,
  ⟨4397820,4630843⟩,
  ⟨4397645,4630677⟩,
  ⟨4397470,4630510⟩,
  ⟨4397295,4630343⟩,
  ⟨4397121,4630177⟩,
  ⟨4396946,4630010⟩,
  ⟨4396772,4629844⟩,
  ⟨4396598,4629678⟩,
  ⟨4396423,4629511⟩,
  ⟨4396249,4629345⟩,
  ⟨4396075,4629179⟩,
  ⟨4395901,4629013⟩,
  ⟨4395727,4628847⟩
]

theorem screenB558500Block02464_02496 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02464 screenB558500Boundary02496 screenB558500Rows02464_02496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 2464 screenB558500Rows02464_02496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows02496_02528 : List CellEndpoint := [
  ⟨4395553,4628681⟩,
  ⟨4395379,4628515⟩,
  ⟨4395205,4628349⟩,
  ⟨4395031,4628183⟩,
  ⟨4394857,4628017⟩,
  ⟨4394683,4627852⟩,
  ⟨4394510,4627686⟩,
  ⟨4394336,4627521⟩,
  ⟨4394163,4627355⟩,
  ⟨4393989,4627190⟩,
  ⟨4393816,4627024⟩,
  ⟨4393643,4626859⟩,
  ⟨4393469,4626694⟩,
  ⟨4393296,4626528⟩,
  ⟨4393123,4626363⟩,
  ⟨4392950,4626198⟩,
  ⟨4392777,4626033⟩,
  ⟨4392604,4625868⟩,
  ⟨4392431,4625703⟩,
  ⟨4392259,4625538⟩,
  ⟨4392086,4625374⟩,
  ⟨4391913,4625209⟩,
  ⟨4391740,4625044⟩,
  ⟨4391568,4624880⟩,
  ⟨4391395,4624715⟩,
  ⟨4391223,4624551⟩,
  ⟨4391051,4624386⟩,
  ⟨4390878,4624222⟩,
  ⟨4390706,4624058⟩,
  ⟨4390534,4623893⟩,
  ⟨4390362,4623729⟩,
  ⟨4390190,4623565⟩
]

theorem screenB558500Block02496_02528 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02496 screenB558500Boundary02528 screenB558500Rows02496_02528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 2496 screenB558500Rows02496_02528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows02528_02560 : List CellEndpoint := [
  ⟨4390018,4623401⟩,
  ⟨4389846,4623237⟩,
  ⟨4389674,4623073⟩,
  ⟨4389502,4622909⟩,
  ⟨4389330,4622745⟩,
  ⟨4389159,4622582⟩,
  ⟨4388987,4622418⟩,
  ⟨4388815,4622254⟩,
  ⟨4388644,4622091⟩,
  ⟨4388472,4621927⟩,
  ⟨4388301,4621764⟩,
  ⟨4388130,4621600⟩,
  ⟨4387959,4621437⟩,
  ⟨4387787,4621274⟩,
  ⟨4387616,4621110⟩,
  ⟨4387445,4620947⟩,
  ⟨4387274,4620784⟩,
  ⟨4387103,4620621⟩,
  ⟨4386932,4620458⟩,
  ⟨4386761,4620295⟩,
  ⟨4386591,4620132⟩,
  ⟨4386420,4619969⟩,
  ⟨4386249,4619807⟩,
  ⟨4386079,4619644⟩,
  ⟨4385908,4619481⟩,
  ⟨4385738,4619319⟩,
  ⟨4385567,4619156⟩,
  ⟨4385397,4618994⟩,
  ⟨4385227,4618831⟩,
  ⟨4385056,4618669⟩,
  ⟨4384886,4618507⟩,
  ⟨4384716,4618344⟩
]

theorem screenB558500Block02528_02560 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02528 screenB558500Boundary02560 screenB558500Rows02528_02560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 2528 screenB558500Rows02528_02560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows02560_02592 : List CellEndpoint := [
  ⟨4384546,4618182⟩,
  ⟨4384376,4618020⟩,
  ⟨4384206,4617858⟩,
  ⟨4384036,4617696⟩,
  ⟨4383867,4617534⟩,
  ⟨4383697,4617372⟩,
  ⟨4383527,4617210⟩,
  ⟨4383358,4617048⟩,
  ⟨4383188,4616887⟩,
  ⟨4383018,4616725⟩,
  ⟨4382849,4616563⟩,
  ⟨4382680,4616402⟩,
  ⟨4382510,4616240⟩,
  ⟨4382341,4616079⟩,
  ⟨4382172,4615918⟩,
  ⟨4382003,4615756⟩,
  ⟨4381834,4615595⟩,
  ⟨4381665,4615434⟩,
  ⟨4381496,4615273⟩,
  ⟨4381327,4615112⟩,
  ⟨4381158,4614951⟩,
  ⟨4380989,4614790⟩,
  ⟨4380820,4614629⟩,
  ⟨4380652,4614468⟩,
  ⟨4380483,4614307⟩,
  ⟨4380315,4614146⟩,
  ⟨4380146,4613986⟩,
  ⟨4379978,4613825⟩,
  ⟨4379809,4613664⟩,
  ⟨4379641,4613504⟩,
  ⟨4379473,4613343⟩,
  ⟨4379304,4613183⟩
]

theorem screenB558500Block02560_02592 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02560 screenB558500Boundary02592 screenB558500Rows02560_02592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 2560 screenB558500Rows02560_02592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows02592_02624 : List CellEndpoint := [
  ⟨4379136,4613023⟩,
  ⟨4378968,4612862⟩,
  ⟨4378800,4612702⟩,
  ⟨4378632,4612542⟩,
  ⟨4378464,4612382⟩,
  ⟨4378297,4612222⟩,
  ⟨4378129,4612062⟩,
  ⟨4377961,4611902⟩,
  ⟨4377793,4611742⟩,
  ⟨4377626,4611582⟩,
  ⟨4377458,4611422⟩,
  ⟨4377291,4611263⟩,
  ⟨4377123,4611103⟩,
  ⟨4376956,4610943⟩,
  ⟨4376789,4610784⟩,
  ⟨4376621,4610624⟩,
  ⟨4376454,4610465⟩,
  ⟨4376287,4610306⟩,
  ⟨4376120,4610146⟩,
  ⟨4375953,4609987⟩,
  ⟨4375786,4609828⟩,
  ⟨4375619,4609669⟩,
  ⟨4375452,4609509⟩,
  ⟨4375285,4609350⟩,
  ⟨4375119,4609191⟩,
  ⟨4374952,4609032⟩,
  ⟨4374785,4608874⟩,
  ⟨4374619,4608715⟩,
  ⟨4374452,4608556⟩,
  ⟨4374286,4608397⟩,
  ⟨4374120,4608239⟩,
  ⟨4373953,4608080⟩
]

theorem screenB558500Block02592_02624 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02592 screenB558500Boundary02624 screenB558500Rows02592_02624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 2592 screenB558500Rows02592_02624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows02624_02656 : List CellEndpoint := [
  ⟨4373787,4607921⟩,
  ⟨4373621,4607763⟩,
  ⟨4373455,4607605⟩,
  ⟨4373288,4607446⟩,
  ⟨4373122,4607288⟩,
  ⟨4372956,4607130⟩,
  ⟨4372791,4606971⟩,
  ⟨4372625,4606813⟩,
  ⟨4372459,4606655⟩,
  ⟨4372293,4606497⟩,
  ⟨4372127,4606339⟩,
  ⟨4371962,4606181⟩,
  ⟨4371796,4606023⟩,
  ⟨4371631,4605865⟩,
  ⟨4371465,4605708⟩,
  ⟨4371300,4605550⟩,
  ⟨4371134,4605392⟩,
  ⟨4370969,4605235⟩,
  ⟨4370804,4605077⟩,
  ⟨4370639,4604919⟩,
  ⟨4370474,4604762⟩,
  ⟨4370308,4604605⟩,
  ⟨4370143,4604447⟩,
  ⟨4369979,4604290⟩,
  ⟨4369814,4604133⟩,
  ⟨4369649,4603976⟩,
  ⟨4369484,4603818⟩,
  ⟨4369319,4603661⟩,
  ⟨4369155,4603504⟩,
  ⟨4368990,4603347⟩,
  ⟨4368825,4603191⟩,
  ⟨4368661,4603034⟩
]

theorem screenB558500Block02624_02656 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02624 screenB558500Boundary02656 screenB558500Rows02624_02656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 2624 screenB558500Rows02624_02656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows02656_02688 : List CellEndpoint := [
  ⟨4368496,4602877⟩,
  ⟨4368332,4602720⟩,
  ⟨4368168,4602563⟩,
  ⟨4368003,4602407⟩,
  ⟨4367839,4602250⟩,
  ⟨4367675,4602094⟩,
  ⟨4367511,4601937⟩,
  ⟨4367347,4601781⟩,
  ⟨4367183,4601624⟩,
  ⟨4367019,4601468⟩,
  ⟨4366855,4601312⟩,
  ⟨4366691,4601156⟩,
  ⟨4366527,4601000⟩,
  ⟨4366364,4600843⟩,
  ⟨4366200,4600687⟩,
  ⟨4366036,4600531⟩,
  ⟨4365873,4600375⟩,
  ⟨4365709,4600220⟩,
  ⟨4365546,4600064⟩,
  ⟨4365383,4599908⟩,
  ⟨4365219,4599752⟩,
  ⟨4365056,4599597⟩,
  ⟨4364893,4599441⟩,
  ⟨4364730,4599285⟩,
  ⟨4364566,4599130⟩,
  ⟨4364403,4598974⟩,
  ⟨4364240,4598819⟩,
  ⟨4364077,4598664⟩,
  ⟨4363915,4598508⟩,
  ⟨4363752,4598353⟩,
  ⟨4363589,4598198⟩,
  ⟨4363426,4598043⟩
]

theorem screenB558500Block02656_02688 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02656 screenB558500Boundary02688 screenB558500Rows02656_02688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 2656 screenB558500Rows02656_02688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows02688_02720 : List CellEndpoint := [
  ⟨4363264,4597888⟩,
  ⟨4363101,4597733⟩,
  ⟨4362938,4597578⟩,
  ⟨4362776,4597423⟩,
  ⟨4362613,4597268⟩,
  ⟨4362451,4597113⟩,
  ⟨4362289,4596958⟩,
  ⟨4362126,4596804⟩,
  ⟨4361964,4596649⟩,
  ⟨4361802,4596494⟩,
  ⟨4361640,4596340⟩,
  ⟨4361478,4596185⟩,
  ⟨4361316,4596031⟩,
  ⟨4361154,4595876⟩,
  ⟨4360992,4595722⟩,
  ⟨4360830,4595568⟩,
  ⟨4360668,4595414⟩,
  ⟨4360506,4595259⟩,
  ⟨4360345,4595105⟩,
  ⟨4360183,4594951⟩,
  ⟨4360022,4594797⟩,
  ⟨4359860,4594643⟩,
  ⟨4359699,4594489⟩,
  ⟨4359537,4594335⟩,
  ⟨4359376,4594181⟩,
  ⟨4359215,4594028⟩,
  ⟨4359053,4593874⟩,
  ⟨4358892,4593720⟩,
  ⟨4358731,4593567⟩,
  ⟨4358570,4593413⟩,
  ⟨4358409,4593260⟩,
  ⟨4358248,4593106⟩
]

theorem screenB558500Block02688_02720 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02688 screenB558500Boundary02720 screenB558500Rows02688_02720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 2688 screenB558500Rows02688_02720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows02720_02752 : List CellEndpoint := [
  ⟨4358087,4592953⟩,
  ⟨4357926,4592799⟩,
  ⟨4357765,4592646⟩,
  ⟨4357604,4592493⟩,
  ⟨4357444,4592340⟩,
  ⟨4357283,4592186⟩,
  ⟨4357122,4592033⟩,
  ⟨4356962,4591880⟩,
  ⟨4356801,4591727⟩,
  ⟨4356641,4591574⟩,
  ⟨4356480,4591421⟩,
  ⟨4356320,4591269⟩,
  ⟨4356160,4591116⟩,
  ⟨4356000,4590963⟩,
  ⟨4355839,4590810⟩,
  ⟨4355679,4590658⟩,
  ⟨4355519,4590505⟩,
  ⟨4355359,4590353⟩,
  ⟨4355199,4590200⟩,
  ⟨4355039,4590048⟩,
  ⟨4354879,4589895⟩,
  ⟨4354720,4589743⟩,
  ⟨4354560,4589591⟩,
  ⟨4354400,4589438⟩,
  ⟨4354241,4589286⟩,
  ⟨4354081,4589134⟩,
  ⟨4353921,4588982⟩,
  ⟨4353762,4588830⟩,
  ⟨4353602,4588678⟩,
  ⟨4353443,4588526⟩,
  ⟨4353284,4588374⟩,
  ⟨4353124,4588222⟩
]

theorem screenB558500Block02720_02752 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02720 screenB558500Boundary02752 screenB558500Rows02720_02752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 2720 screenB558500Rows02720_02752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows02752_02784 : List CellEndpoint := [
  ⟨4352965,4588071⟩,
  ⟨4352806,4587919⟩,
  ⟨4352647,4587767⟩,
  ⟨4352488,4587616⟩,
  ⟨4352329,4587464⟩,
  ⟨4352170,4587312⟩,
  ⟨4352011,4587161⟩,
  ⟨4351852,4587010⟩,
  ⟨4351693,4586858⟩,
  ⟨4351534,4586707⟩,
  ⟨4351376,4586556⟩,
  ⟨4351217,4586404⟩,
  ⟨4351058,4586253⟩,
  ⟨4350900,4586102⟩,
  ⟨4350741,4585951⟩,
  ⟨4350583,4585800⟩,
  ⟨4350425,4585649⟩,
  ⟨4350266,4585498⟩,
  ⟨4350108,4585347⟩,
  ⟨4349950,4585196⟩,
  ⟨4349792,4585046⟩,
  ⟨4349633,4584895⟩,
  ⟨4349475,4584744⟩,
  ⟨4349317,4584594⟩,
  ⟨4349159,4584443⟩,
  ⟨4349001,4584292⟩,
  ⟨4348843,4584142⟩,
  ⟨4348686,4583992⟩,
  ⟨4348528,4583841⟩,
  ⟨4348370,4583691⟩,
  ⟨4348212,4583541⟩,
  ⟨4348055,4583390⟩
]

theorem screenB558500Block02752_02784 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02752 screenB558500Boundary02784 screenB558500Rows02752_02784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 2752 screenB558500Rows02752_02784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows02784_02816 : List CellEndpoint := [
  ⟨4347897,4583240⟩,
  ⟨4347740,4583090⟩,
  ⟨4347582,4582940⟩,
  ⟨4347425,4582790⟩,
  ⟨4347267,4582640⟩,
  ⟨4347110,4582490⟩,
  ⟨4346953,4582340⟩,
  ⟨4346796,4582190⟩,
  ⟨4346639,4582041⟩,
  ⟨4346481,4581891⟩,
  ⟨4346324,4581741⟩,
  ⟨4346167,4581591⟩,
  ⟨4346010,4581442⟩,
  ⟨4345854,4581292⟩,
  ⟨4345697,4581143⟩,
  ⟨4345540,4580993⟩,
  ⟨4345383,4580844⟩,
  ⟨4345226,4580695⟩,
  ⟨4345070,4580545⟩,
  ⟨4344913,4580396⟩,
  ⟨4344757,4580247⟩,
  ⟨4344600,4580098⟩,
  ⟨4344444,4579949⟩,
  ⟨4344287,4579800⟩,
  ⟨4344131,4579651⟩,
  ⟨4343975,4579502⟩,
  ⟨4343818,4579353⟩,
  ⟨4343662,4579204⟩,
  ⟨4343506,4579055⟩,
  ⟨4343350,4578906⟩,
  ⟨4343194,4578758⟩,
  ⟨4343038,4578609⟩
]

theorem screenB558500Block02784_02816 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02784 screenB558500Boundary02816 screenB558500Rows02784_02816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 2784 screenB558500Rows02784_02816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows02816_02848 : List CellEndpoint := [
  ⟨4342882,4578460⟩,
  ⟨4342726,4578312⟩,
  ⟨4342570,4578163⟩,
  ⟨4342414,4578015⟩,
  ⟨4342259,4577866⟩,
  ⟨4342103,4577718⟩,
  ⟨4341947,4577570⟩,
  ⟨4341792,4577421⟩,
  ⟨4341636,4577273⟩,
  ⟨4341481,4577125⟩,
  ⟨4341325,4576977⟩,
  ⟨4341170,4576829⟩,
  ⟨4341015,4576681⟩,
  ⟨4340859,4576533⟩,
  ⟨4340704,4576385⟩,
  ⟨4340549,4576237⟩,
  ⟨4340394,4576089⟩,
  ⟨4340239,4575941⟩,
  ⟨4340083,4575794⟩,
  ⟨4339929,4575646⟩,
  ⟨4339774,4575498⟩,
  ⟨4339619,4575351⟩,
  ⟨4339464,4575203⟩,
  ⟨4339309,4575055⟩,
  ⟨4339154,4574908⟩,
  ⟨4339000,4574761⟩,
  ⟨4338845,4574613⟩,
  ⟨4338690,4574466⟩,
  ⟨4338536,4574319⟩,
  ⟨4338381,4574171⟩,
  ⟨4338227,4574024⟩,
  ⟨4338072,4573877⟩
]

theorem screenB558500Block02816_02848 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02816 screenB558500Boundary02848 screenB558500Rows02816_02848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 2816 screenB558500Rows02816_02848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows02848_02880 : List CellEndpoint := [
  ⟨4337918,4573730⟩,
  ⟨4337764,4573583⟩,
  ⟨4337609,4573436⟩,
  ⟨4337455,4573289⟩,
  ⟨4337301,4573142⟩,
  ⟨4337147,4572995⟩,
  ⟨4336993,4572849⟩,
  ⟨4336839,4572702⟩,
  ⟨4336685,4572555⟩,
  ⟨4336531,4572408⟩,
  ⟨4336377,4572262⟩,
  ⟨4336223,4572115⟩,
  ⟨4336070,4571969⟩,
  ⟨4335916,4571822⟩,
  ⟨4335762,4571676⟩,
  ⟨4335609,4571529⟩,
  ⟨4335455,4571383⟩,
  ⟨4335302,4571237⟩,
  ⟨4335148,4571091⟩,
  ⟨4334995,4570944⟩,
  ⟨4334841,4570798⟩,
  ⟨4334688,4570652⟩,
  ⟨4334535,4570506⟩,
  ⟨4334381,4570360⟩,
  ⟨4334228,4570214⟩,
  ⟨4334075,4570068⟩,
  ⟨4333922,4569922⟩,
  ⟨4333769,4569777⟩,
  ⟨4333616,4569631⟩,
  ⟨4333463,4569485⟩,
  ⟨4333310,4569339⟩,
  ⟨4333157,4569194⟩
]

theorem screenB558500Block02848_02880 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02848 screenB558500Boundary02880 screenB558500Rows02848_02880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 2848 screenB558500Rows02848_02880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows02880_02912 : List CellEndpoint := [
  ⟨4333004,4569048⟩,
  ⟨4332852,4568903⟩,
  ⟨4332699,4568757⟩,
  ⟨4332546,4568612⟩,
  ⟨4332394,4568466⟩,
  ⟨4332241,4568321⟩,
  ⟨4332089,4568176⟩,
  ⟨4331936,4568030⟩,
  ⟨4331784,4567885⟩,
  ⟨4331631,4567740⟩,
  ⟨4331479,4567595⟩,
  ⟨4331327,4567450⟩,
  ⟨4331175,4567305⟩,
  ⟨4331022,4567160⟩,
  ⟨4330870,4567015⟩,
  ⟨4330718,4566870⟩,
  ⟨4330566,4566725⟩,
  ⟨4330414,4566580⟩,
  ⟨4330262,4566435⟩,
  ⟨4330110,4566291⟩,
  ⟨4329959,4566146⟩,
  ⟨4329807,4566001⟩,
  ⟨4329655,4565857⟩,
  ⟨4329503,4565712⟩,
  ⟨4329352,4565568⟩,
  ⟨4329200,4565423⟩,
  ⟨4329049,4565279⟩,
  ⟨4328897,4565135⟩,
  ⟨4328746,4564990⟩,
  ⟨4328594,4564846⟩,
  ⟨4328443,4564702⟩,
  ⟨4328291,4564558⟩
]

theorem screenB558500Block02880_02912 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02880 screenB558500Boundary02912 screenB558500Rows02880_02912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 2880 screenB558500Rows02880_02912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows02912_02944 : List CellEndpoint := [
  ⟨4328140,4564414⟩,
  ⟨4327989,4564270⟩,
  ⟨4327838,4564125⟩,
  ⟨4327687,4563982⟩,
  ⟨4327536,4563838⟩,
  ⟨4327385,4563694⟩,
  ⟨4327234,4563550⟩,
  ⟨4327083,4563406⟩,
  ⟨4326932,4563262⟩,
  ⟨4326781,4563119⟩,
  ⟨4326630,4562975⟩,
  ⟨4326479,4562831⟩,
  ⟨4326329,4562688⟩,
  ⟨4326178,4562544⟩,
  ⟨4326027,4562401⟩,
  ⟨4325877,4562257⟩,
  ⟨4325726,4562114⟩,
  ⟨4325576,4561970⟩,
  ⟨4325425,4561827⟩,
  ⟨4325275,4561684⟩,
  ⟨4325125,4561541⟩,
  ⟨4324974,4561397⟩,
  ⟨4324824,4561254⟩,
  ⟨4324674,4561111⟩,
  ⟨4324524,4560968⟩,
  ⟨4324374,4560825⟩,
  ⟨4324224,4560682⟩,
  ⟨4324074,4560539⟩,
  ⟨4323924,4560396⟩,
  ⟨4323774,4560254⟩,
  ⟨4323624,4560111⟩,
  ⟨4323474,4559968⟩
]

theorem screenB558500Block02912_02944 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02912 screenB558500Boundary02944 screenB558500Rows02912_02944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 2912 screenB558500Rows02912_02944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows02944_02976 : List CellEndpoint := [
  ⟨4323324,4559825⟩,
  ⟨4323174,4559683⟩,
  ⟨4323025,4559540⟩,
  ⟨4322875,4559398⟩,
  ⟨4322725,4559255⟩,
  ⟨4322576,4559113⟩,
  ⟨4322426,4558970⟩,
  ⟨4322277,4558828⟩,
  ⟨4322128,4558686⟩,
  ⟨4321978,4558543⟩,
  ⟨4321829,4558401⟩,
  ⟨4321680,4558259⟩,
  ⟨4321530,4558117⟩,
  ⟨4321381,4557975⟩,
  ⟨4321232,4557832⟩,
  ⟨4321083,4557690⟩,
  ⟨4320934,4557548⟩,
  ⟨4320785,4557407⟩,
  ⟨4320636,4557265⟩,
  ⟨4320487,4557123⟩,
  ⟨4320338,4556981⟩,
  ⟨4320189,4556839⟩,
  ⟨4320041,4556698⟩,
  ⟨4319892,4556556⟩,
  ⟨4319743,4556414⟩,
  ⟨4319594,4556273⟩,
  ⟨4319446,4556131⟩,
  ⟨4319297,4555990⟩,
  ⟨4319149,4555848⟩,
  ⟨4319000,4555707⟩,
  ⟨4318852,4555565⟩,
  ⟨4318704,4555424⟩
]

theorem screenB558500Block02944_02976 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02944 screenB558500Boundary02976 screenB558500Rows02944_02976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 2944 screenB558500Rows02944_02976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows02976_03008 : List CellEndpoint := [
  ⟨4318555,4555283⟩,
  ⟨4318407,4555141⟩,
  ⟨4318259,4555000⟩,
  ⟨4318111,4554859⟩,
  ⟨4317962,4554718⟩,
  ⟨4317814,4554577⟩,
  ⟨4317666,4554436⟩,
  ⟨4317518,4554295⟩,
  ⟨4317370,4554154⟩,
  ⟨4317222,4554013⟩,
  ⟨4317075,4553872⟩,
  ⟨4316927,4553731⟩,
  ⟨4316779,4553591⟩,
  ⟨4316631,4553450⟩,
  ⟨4316484,4553309⟩,
  ⟨4316336,4553169⟩,
  ⟨4316188,4553028⟩,
  ⟨4316041,4552888⟩,
  ⟨4315893,4552747⟩,
  ⟨4315746,4552607⟩,
  ⟨4315598,4552466⟩,
  ⟨4315451,4552326⟩,
  ⟨4315304,4552185⟩,
  ⟨4315156,4552045⟩,
  ⟨4315009,4551905⟩,
  ⟨4314862,4551765⟩,
  ⟨4314715,4551625⟩,
  ⟨4314568,4551484⟩,
  ⟨4314421,4551344⟩,
  ⟨4314273,4551204⟩,
  ⟨4314127,4551064⟩,
  ⟨4313980,4550924⟩
]

theorem screenB558500Block02976_03008 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02976 screenB558500Boundary03008 screenB558500Rows02976_03008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 2976 screenB558500Rows02976_03008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows03008_03040 : List CellEndpoint := [
  ⟨4313833,4550784⟩,
  ⟨4313686,4550645⟩,
  ⟨4313539,4550505⟩,
  ⟨4313392,4550365⟩,
  ⟨4313246,4550225⟩,
  ⟨4313099,4550086⟩,
  ⟨4312952,4549946⟩,
  ⟨4312806,4549806⟩,
  ⟨4312659,4549667⟩,
  ⟨4312513,4549527⟩,
  ⟨4312366,4549388⟩,
  ⟨4312220,4549248⟩,
  ⟨4312073,4549109⟩,
  ⟨4311927,4548970⟩,
  ⟨4311781,4548830⟩,
  ⟨4311635,4548691⟩,
  ⟨4311488,4548552⟩,
  ⟨4311342,4548413⟩,
  ⟨4311196,4548273⟩,
  ⟨4311050,4548134⟩,
  ⟨4310904,4547995⟩,
  ⟨4310758,4547856⟩,
  ⟨4310612,4547717⟩,
  ⟨4310466,4547578⟩,
  ⟨4310321,4547439⟩,
  ⟨4310175,4547301⟩,
  ⟨4310029,4547162⟩,
  ⟨4309883,4547023⟩,
  ⟨4309738,4546884⟩,
  ⟨4309592,4546746⟩,
  ⟨4309446,4546607⟩,
  ⟨4309301,4546468⟩
]

theorem screenB558500Block03008_03040 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03008 screenB558500Boundary03040 screenB558500Rows03008_03040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 3008 screenB558500Rows03008_03040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows03040_03072 : List CellEndpoint := [
  ⟨4309155,4546330⟩,
  ⟨4309010,4546191⟩,
  ⟨4308865,4546053⟩,
  ⟨4308719,4545914⟩,
  ⟨4308574,4545776⟩,
  ⟨4308429,4545638⟩,
  ⟨4308283,4545499⟩,
  ⟨4308138,4545361⟩,
  ⟨4307993,4545223⟩,
  ⟨4307848,4545085⟩,
  ⟨4307703,4544947⟩,
  ⟨4307558,4544808⟩,
  ⟨4307413,4544670⟩,
  ⟨4307268,4544532⟩,
  ⟨4307123,4544394⟩,
  ⟨4306978,4544256⟩,
  ⟨4306833,4544119⟩,
  ⟨4306689,4543981⟩,
  ⟨4306544,4543843⟩,
  ⟨4306399,4543705⟩,
  ⟨4306255,4543567⟩,
  ⟨4306110,4543430⟩,
  ⟨4305966,4543292⟩,
  ⟨4305821,4543154⟩,
  ⟨4305677,4543017⟩,
  ⟨4305532,4542879⟩,
  ⟨4305388,4542742⟩,
  ⟨4305243,4542604⟩,
  ⟨4305099,4542467⟩,
  ⟨4304955,4542330⟩,
  ⟨4304811,4542192⟩,
  ⟨4304667,4542055⟩
]

theorem screenB558500Block03040_03072 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03040 screenB558500Boundary03072 screenB558500Rows03040_03072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 3040 screenB558500Rows03040_03072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows02048_02112 : List CellEndpoint := screenB558500Rows02048_02080++screenB558500Rows02080_02112
theorem screenB558500Block02048_02112 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02048 screenB558500Boundary02112 screenB558500Rows02048_02112 :=
  screenB558500Block02048_02080.append screenB558500Block02080_02112

def screenB558500Rows02112_02176 : List CellEndpoint := screenB558500Rows02112_02144++screenB558500Rows02144_02176
theorem screenB558500Block02112_02176 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02112 screenB558500Boundary02176 screenB558500Rows02112_02176 :=
  screenB558500Block02112_02144.append screenB558500Block02144_02176

def screenB558500Rows02048_02176 : List CellEndpoint := screenB558500Rows02048_02112++screenB558500Rows02112_02176
theorem screenB558500Block02048_02176 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02048 screenB558500Boundary02176 screenB558500Rows02048_02176 :=
  screenB558500Block02048_02112.append screenB558500Block02112_02176

def screenB558500Rows02176_02240 : List CellEndpoint := screenB558500Rows02176_02208++screenB558500Rows02208_02240
theorem screenB558500Block02176_02240 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02176 screenB558500Boundary02240 screenB558500Rows02176_02240 :=
  screenB558500Block02176_02208.append screenB558500Block02208_02240

def screenB558500Rows02240_02304 : List CellEndpoint := screenB558500Rows02240_02272++screenB558500Rows02272_02304
theorem screenB558500Block02240_02304 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02240 screenB558500Boundary02304 screenB558500Rows02240_02304 :=
  screenB558500Block02240_02272.append screenB558500Block02272_02304

def screenB558500Rows02176_02304 : List CellEndpoint := screenB558500Rows02176_02240++screenB558500Rows02240_02304
theorem screenB558500Block02176_02304 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02176 screenB558500Boundary02304 screenB558500Rows02176_02304 :=
  screenB558500Block02176_02240.append screenB558500Block02240_02304

def screenB558500Rows02048_02304 : List CellEndpoint := screenB558500Rows02048_02176++screenB558500Rows02176_02304
theorem screenB558500Block02048_02304 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02048 screenB558500Boundary02304 screenB558500Rows02048_02304 :=
  screenB558500Block02048_02176.append screenB558500Block02176_02304

def screenB558500Rows02304_02368 : List CellEndpoint := screenB558500Rows02304_02336++screenB558500Rows02336_02368
theorem screenB558500Block02304_02368 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02304 screenB558500Boundary02368 screenB558500Rows02304_02368 :=
  screenB558500Block02304_02336.append screenB558500Block02336_02368

def screenB558500Rows02368_02432 : List CellEndpoint := screenB558500Rows02368_02400++screenB558500Rows02400_02432
theorem screenB558500Block02368_02432 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02368 screenB558500Boundary02432 screenB558500Rows02368_02432 :=
  screenB558500Block02368_02400.append screenB558500Block02400_02432

def screenB558500Rows02304_02432 : List CellEndpoint := screenB558500Rows02304_02368++screenB558500Rows02368_02432
theorem screenB558500Block02304_02432 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02304 screenB558500Boundary02432 screenB558500Rows02304_02432 :=
  screenB558500Block02304_02368.append screenB558500Block02368_02432

def screenB558500Rows02432_02496 : List CellEndpoint := screenB558500Rows02432_02464++screenB558500Rows02464_02496
theorem screenB558500Block02432_02496 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02432 screenB558500Boundary02496 screenB558500Rows02432_02496 :=
  screenB558500Block02432_02464.append screenB558500Block02464_02496

def screenB558500Rows02496_02560 : List CellEndpoint := screenB558500Rows02496_02528++screenB558500Rows02528_02560
theorem screenB558500Block02496_02560 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02496 screenB558500Boundary02560 screenB558500Rows02496_02560 :=
  screenB558500Block02496_02528.append screenB558500Block02528_02560

def screenB558500Rows02432_02560 : List CellEndpoint := screenB558500Rows02432_02496++screenB558500Rows02496_02560
theorem screenB558500Block02432_02560 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02432 screenB558500Boundary02560 screenB558500Rows02432_02560 :=
  screenB558500Block02432_02496.append screenB558500Block02496_02560

def screenB558500Rows02304_02560 : List CellEndpoint := screenB558500Rows02304_02432++screenB558500Rows02432_02560
theorem screenB558500Block02304_02560 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02304 screenB558500Boundary02560 screenB558500Rows02304_02560 :=
  screenB558500Block02304_02432.append screenB558500Block02432_02560

def screenB558500Rows02048_02560 : List CellEndpoint := screenB558500Rows02048_02304++screenB558500Rows02304_02560
theorem screenB558500Block02048_02560 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02048 screenB558500Boundary02560 screenB558500Rows02048_02560 :=
  screenB558500Block02048_02304.append screenB558500Block02304_02560

def screenB558500Rows02560_02624 : List CellEndpoint := screenB558500Rows02560_02592++screenB558500Rows02592_02624
theorem screenB558500Block02560_02624 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02560 screenB558500Boundary02624 screenB558500Rows02560_02624 :=
  screenB558500Block02560_02592.append screenB558500Block02592_02624

def screenB558500Rows02624_02688 : List CellEndpoint := screenB558500Rows02624_02656++screenB558500Rows02656_02688
theorem screenB558500Block02624_02688 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02624 screenB558500Boundary02688 screenB558500Rows02624_02688 :=
  screenB558500Block02624_02656.append screenB558500Block02656_02688

def screenB558500Rows02560_02688 : List CellEndpoint := screenB558500Rows02560_02624++screenB558500Rows02624_02688
theorem screenB558500Block02560_02688 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02560 screenB558500Boundary02688 screenB558500Rows02560_02688 :=
  screenB558500Block02560_02624.append screenB558500Block02624_02688

def screenB558500Rows02688_02752 : List CellEndpoint := screenB558500Rows02688_02720++screenB558500Rows02720_02752
theorem screenB558500Block02688_02752 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02688 screenB558500Boundary02752 screenB558500Rows02688_02752 :=
  screenB558500Block02688_02720.append screenB558500Block02720_02752

def screenB558500Rows02752_02816 : List CellEndpoint := screenB558500Rows02752_02784++screenB558500Rows02784_02816
theorem screenB558500Block02752_02816 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02752 screenB558500Boundary02816 screenB558500Rows02752_02816 :=
  screenB558500Block02752_02784.append screenB558500Block02784_02816

def screenB558500Rows02688_02816 : List CellEndpoint := screenB558500Rows02688_02752++screenB558500Rows02752_02816
theorem screenB558500Block02688_02816 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02688 screenB558500Boundary02816 screenB558500Rows02688_02816 :=
  screenB558500Block02688_02752.append screenB558500Block02752_02816

def screenB558500Rows02560_02816 : List CellEndpoint := screenB558500Rows02560_02688++screenB558500Rows02688_02816
theorem screenB558500Block02560_02816 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02560 screenB558500Boundary02816 screenB558500Rows02560_02816 :=
  screenB558500Block02560_02688.append screenB558500Block02688_02816

def screenB558500Rows02816_02880 : List CellEndpoint := screenB558500Rows02816_02848++screenB558500Rows02848_02880
theorem screenB558500Block02816_02880 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02816 screenB558500Boundary02880 screenB558500Rows02816_02880 :=
  screenB558500Block02816_02848.append screenB558500Block02848_02880

def screenB558500Rows02880_02944 : List CellEndpoint := screenB558500Rows02880_02912++screenB558500Rows02912_02944
theorem screenB558500Block02880_02944 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02880 screenB558500Boundary02944 screenB558500Rows02880_02944 :=
  screenB558500Block02880_02912.append screenB558500Block02912_02944

def screenB558500Rows02816_02944 : List CellEndpoint := screenB558500Rows02816_02880++screenB558500Rows02880_02944
theorem screenB558500Block02816_02944 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02816 screenB558500Boundary02944 screenB558500Rows02816_02944 :=
  screenB558500Block02816_02880.append screenB558500Block02880_02944

def screenB558500Rows02944_03008 : List CellEndpoint := screenB558500Rows02944_02976++screenB558500Rows02976_03008
theorem screenB558500Block02944_03008 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02944 screenB558500Boundary03008 screenB558500Rows02944_03008 :=
  screenB558500Block02944_02976.append screenB558500Block02976_03008

def screenB558500Rows03008_03072 : List CellEndpoint := screenB558500Rows03008_03040++screenB558500Rows03040_03072
theorem screenB558500Block03008_03072 : GridCertificateBlock screenB558500Parameters screenB558500Boundary03008 screenB558500Boundary03072 screenB558500Rows03008_03072 :=
  screenB558500Block03008_03040.append screenB558500Block03040_03072

def screenB558500Rows02944_03072 : List CellEndpoint := screenB558500Rows02944_03008++screenB558500Rows03008_03072
theorem screenB558500Block02944_03072 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02944 screenB558500Boundary03072 screenB558500Rows02944_03072 :=
  screenB558500Block02944_03008.append screenB558500Block03008_03072

def screenB558500Rows02816_03072 : List CellEndpoint := screenB558500Rows02816_02944++screenB558500Rows02944_03072
theorem screenB558500Block02816_03072 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02816 screenB558500Boundary03072 screenB558500Rows02816_03072 :=
  screenB558500Block02816_02944.append screenB558500Block02944_03072

def screenB558500Rows02560_03072 : List CellEndpoint := screenB558500Rows02560_02816++screenB558500Rows02816_03072
theorem screenB558500Block02560_03072 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02560 screenB558500Boundary03072 screenB558500Rows02560_03072 :=
  screenB558500Block02560_02816.append screenB558500Block02816_03072

def screenB558500Rows02048_03072 : List CellEndpoint := screenB558500Rows02048_02560++screenB558500Rows02560_03072
theorem screenB558500Block02048_03072 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02048 screenB558500Boundary03072 screenB558500Rows02048_03072 :=
  screenB558500Block02048_02560.append screenB558500Block02560_03072

end V8.RealModel.ScreenGrid
