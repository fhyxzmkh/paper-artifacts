import V8Math.ScreenA322300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA322300Rows02560_02592 : List CellEndpoint := [
  ⟨4255805,4495590⟩,
  ⟨4255630,4495424⟩,
  ⟨4255455,4495258⟩,
  ⟨4255281,4495091⟩,
  ⟨4255106,4494925⟩,
  ⟨4254932,4494759⟩,
  ⟨4254758,4494594⟩,
  ⟨4254583,4494428⟩,
  ⟨4254409,4494262⟩,
  ⟨4254235,4494096⟩,
  ⟨4254061,4493931⟩,
  ⟨4253887,4493765⟩,
  ⟨4253713,4493599⟩,
  ⟨4253539,4493434⟩,
  ⟨4253365,4493269⟩,
  ⟨4253191,4493103⟩,
  ⟨4253017,4492938⟩,
  ⟨4252844,4492773⟩,
  ⟨4252670,4492607⟩,
  ⟨4252496,4492442⟩,
  ⟨4252323,4492277⟩,
  ⟨4252149,4492112⟩,
  ⟨4251976,4491947⟩,
  ⟨4251803,4491782⟩,
  ⟨4251629,4491618⟩,
  ⟨4251456,4491453⟩,
  ⟨4251283,4491288⟩,
  ⟨4251110,4491123⟩,
  ⟨4250937,4490959⟩,
  ⟨4250764,4490794⟩,
  ⟨4250591,4490630⟩,
  ⟨4250418,4490465⟩
]

theorem screenA322300Block02560_02592 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02560 screenA322300Boundary02592 screenA322300Rows02560_02592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 2560 screenA322300Rows02560_02592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows02592_02624 : List CellEndpoint := [
  ⟨4250245,4490301⟩,
  ⟨4250073,4490137⟩,
  ⟨4249900,4489972⟩,
  ⟨4249727,4489808⟩,
  ⟨4249555,4489644⟩,
  ⟨4249382,4489480⟩,
  ⟨4249210,4489316⟩,
  ⟨4249038,4489152⟩,
  ⟨4248865,4488988⟩,
  ⟨4248693,4488824⟩,
  ⟨4248521,4488660⟩,
  ⟨4248349,4488497⟩,
  ⟨4248177,4488333⟩,
  ⟨4248005,4488169⟩,
  ⟨4247833,4488006⟩,
  ⟨4247661,4487842⟩,
  ⟨4247489,4487679⟩,
  ⟨4247317,4487515⟩,
  ⟨4247145,4487352⟩,
  ⟨4246974,4487189⟩,
  ⟨4246802,4487025⟩,
  ⟨4246631,4486862⟩,
  ⟨4246459,4486699⟩,
  ⟨4246288,4486536⟩,
  ⟨4246116,4486373⟩,
  ⟨4245945,4486210⟩,
  ⟨4245774,4486047⟩,
  ⟨4245603,4485885⟩,
  ⟨4245432,4485722⟩,
  ⟨4245261,4485559⟩,
  ⟨4245090,4485396⟩,
  ⟨4244919,4485234⟩
]

theorem screenA322300Block02592_02624 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02592 screenA322300Boundary02624 screenA322300Rows02592_02624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 2592 screenA322300Rows02592_02624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows02624_02656 : List CellEndpoint := [
  ⟨4244748,4485071⟩,
  ⟨4244577,4484909⟩,
  ⟨4244406,4484746⟩,
  ⟨4244235,4484584⟩,
  ⟨4244065,4484422⟩,
  ⟨4243894,4484259⟩,
  ⟨4243724,4484097⟩,
  ⟨4243553,4483935⟩,
  ⟨4243383,4483773⟩,
  ⟨4243212,4483611⟩,
  ⟨4243042,4483449⟩,
  ⟨4242872,4483287⟩,
  ⟨4242702,4483125⟩,
  ⟨4242532,4482963⟩,
  ⟨4242362,4482802⟩,
  ⟨4242192,4482640⟩,
  ⟨4242022,4482478⟩,
  ⟨4241852,4482317⟩,
  ⟨4241682,4482155⟩,
  ⟨4241512,4481994⟩,
  ⟨4241342,4481832⟩,
  ⟨4241173,4481671⟩,
  ⟨4241003,4481509⟩,
  ⟨4240834,4481348⟩,
  ⟨4240664,4481187⟩,
  ⟨4240495,4481026⟩,
  ⟨4240325,4480865⟩,
  ⟨4240156,4480704⟩,
  ⟨4239987,4480543⟩,
  ⟨4239818,4480382⟩,
  ⟨4239648,4480221⟩,
  ⟨4239479,4480060⟩
]

theorem screenA322300Block02624_02656 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02624 screenA322300Boundary02656 screenA322300Rows02624_02656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 2624 screenA322300Rows02624_02656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows02656_02688 : List CellEndpoint := [
  ⟨4239310,4479899⟩,
  ⟨4239141,4479739⟩,
  ⟨4238973,4479578⟩,
  ⟨4238804,4479417⟩,
  ⟨4238635,4479257⟩,
  ⟨4238466,4479096⟩,
  ⟨4238297,4478936⟩,
  ⟨4238129,4478776⟩,
  ⟨4237960,4478615⟩,
  ⟨4237792,4478455⟩,
  ⟨4237623,4478295⟩,
  ⟨4237455,4478135⟩,
  ⟨4237287,4477975⟩,
  ⟨4237118,4477815⟩,
  ⟨4236950,4477655⟩,
  ⟨4236782,4477495⟩,
  ⟨4236614,4477335⟩,
  ⟨4236446,4477175⟩,
  ⟨4236278,4477015⟩,
  ⟨4236110,4476856⟩,
  ⟨4235942,4476696⟩,
  ⟨4235774,4476536⟩,
  ⟨4235606,4476377⟩,
  ⟨4235439,4476217⟩,
  ⟨4235271,4476058⟩,
  ⟨4235103,4475898⟩,
  ⟨4234936,4475739⟩,
  ⟨4234768,4475580⟩,
  ⟨4234601,4475421⟩,
  ⟨4234434,4475261⟩,
  ⟨4234266,4475102⟩,
  ⟨4234099,4474943⟩
]

theorem screenA322300Block02656_02688 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02656 screenA322300Boundary02688 screenA322300Rows02656_02688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 2656 screenA322300Rows02656_02688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows02688_02720 : List CellEndpoint := [
  ⟨4233932,4474784⟩,
  ⟨4233765,4474625⟩,
  ⟨4233598,4474466⟩,
  ⟨4233431,4474307⟩,
  ⟨4233264,4474149⟩,
  ⟨4233097,4473990⟩,
  ⟨4232930,4473831⟩,
  ⟨4232763,4473673⟩,
  ⟨4232596,4473514⟩,
  ⟨4232430,4473356⟩,
  ⟨4232263,4473197⟩,
  ⟨4232096,4473039⟩,
  ⟨4231930,4472880⟩,
  ⟨4231763,4472722⟩,
  ⟨4231597,4472564⟩,
  ⟨4231431,4472406⟩,
  ⟨4231264,4472247⟩,
  ⟨4231098,4472089⟩,
  ⟨4230932,4471931⟩,
  ⟨4230766,4471773⟩,
  ⟨4230600,4471615⟩,
  ⟨4230434,4471457⟩,
  ⟨4230268,4471300⟩,
  ⟨4230102,4471142⟩,
  ⟨4229936,4470984⟩,
  ⟨4229770,4470826⟩,
  ⟨4229604,4470669⟩,
  ⟨4229439,4470511⟩,
  ⟨4229273,4470354⟩,
  ⟨4229107,4470196⟩,
  ⟨4228942,4470039⟩,
  ⟨4228776,4469881⟩
]

theorem screenA322300Block02688_02720 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02688 screenA322300Boundary02720 screenA322300Rows02688_02720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 2688 screenA322300Rows02688_02720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows02720_02752 : List CellEndpoint := [
  ⟨4228611,4469724⟩,
  ⟨4228445,4469567⟩,
  ⟨4228280,4469410⟩,
  ⟨4228115,4469253⟩,
  ⟨4227950,4469096⟩,
  ⟨4227785,4468938⟩,
  ⟨4227619,4468781⟩,
  ⟨4227454,4468625⟩,
  ⟨4227289,4468468⟩,
  ⟨4227124,4468311⟩,
  ⟨4226960,4468154⟩,
  ⟨4226795,4467997⟩,
  ⟨4226630,4467841⟩,
  ⟨4226465,4467684⟩,
  ⟨4226301,4467527⟩,
  ⟨4226136,4467371⟩,
  ⟨4225971,4467215⟩,
  ⟨4225807,4467058⟩,
  ⟨4225643,4466902⟩,
  ⟨4225478,4466745⟩,
  ⟨4225314,4466589⟩,
  ⟨4225150,4466433⟩,
  ⟨4224985,4466277⟩,
  ⟨4224821,4466121⟩,
  ⟨4224657,4465965⟩,
  ⟨4224493,4465809⟩,
  ⟨4224329,4465653⟩,
  ⟨4224165,4465497⟩,
  ⟨4224001,4465341⟩,
  ⟨4223837,4465185⟩,
  ⟨4223673,4465030⟩,
  ⟨4223510,4464874⟩
]

theorem screenA322300Block02720_02752 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02720 screenA322300Boundary02752 screenA322300Rows02720_02752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 2720 screenA322300Rows02720_02752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows02752_02784 : List CellEndpoint := [
  ⟨4223346,4464718⟩,
  ⟨4223182,4464563⟩,
  ⟨4223019,4464407⟩,
  ⟨4222855,4464252⟩,
  ⟨4222692,4464096⟩,
  ⟨4222528,4463941⟩,
  ⟨4222365,4463785⟩,
  ⟨4222202,4463630⟩,
  ⟨4222038,4463475⟩,
  ⟨4221875,4463320⟩,
  ⟨4221712,4463165⟩,
  ⟨4221549,4463010⟩,
  ⟨4221386,4462855⟩,
  ⟨4221223,4462700⟩,
  ⟨4221060,4462545⟩,
  ⟨4220897,4462390⟩,
  ⟨4220734,4462235⟩,
  ⟨4220572,4462080⟩,
  ⟨4220409,4461926⟩,
  ⟨4220246,4461771⟩,
  ⟨4220084,4461616⟩,
  ⟨4219921,4461462⟩,
  ⟨4219758,4461307⟩,
  ⟨4219596,4461153⟩,
  ⟨4219434,4460998⟩,
  ⟨4219271,4460844⟩,
  ⟨4219109,4460690⟩,
  ⟨4218947,4460536⟩,
  ⟨4218784,4460381⟩,
  ⟨4218622,4460227⟩,
  ⟨4218460,4460073⟩,
  ⟨4218298,4459919⟩
]

theorem screenA322300Block02752_02784 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02752 screenA322300Boundary02784 screenA322300Rows02752_02784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 2752 screenA322300Rows02752_02784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows02784_02816 : List CellEndpoint := [
  ⟨4218136,4459765⟩,
  ⟨4217974,4459611⟩,
  ⟨4217812,4459457⟩,
  ⟨4217651,4459303⟩,
  ⟨4217489,4459150⟩,
  ⟨4217327,4458996⟩,
  ⟨4217165,4458842⟩,
  ⟨4217004,4458688⟩,
  ⟨4216842,4458535⟩,
  ⟨4216681,4458381⟩,
  ⟨4216519,4458228⟩,
  ⟨4216358,4458074⟩,
  ⟨4216196,4457921⟩,
  ⟨4216035,4457768⟩,
  ⟨4215874,4457614⟩,
  ⟨4215713,4457461⟩,
  ⟨4215551,4457308⟩,
  ⟨4215390,4457155⟩,
  ⟨4215229,4457002⟩,
  ⟨4215068,4456849⟩,
  ⟨4214907,4456696⟩,
  ⟨4214747,4456543⟩,
  ⟨4214586,4456390⟩,
  ⟨4214425,4456237⟩,
  ⟨4214264,4456084⟩,
  ⟨4214103,4455931⟩,
  ⟨4213943,4455779⟩,
  ⟨4213782,4455626⟩,
  ⟨4213622,4455473⟩,
  ⟨4213461,4455321⟩,
  ⟨4213301,4455168⟩,
  ⟨4213140,4455016⟩
]

theorem screenA322300Block02784_02816 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02784 screenA322300Boundary02816 screenA322300Rows02784_02816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 2784 screenA322300Rows02784_02816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows02816_02848 : List CellEndpoint := [
  ⟨4212980,4454863⟩,
  ⟨4212820,4454711⟩,
  ⟨4212660,4454559⟩,
  ⟨4212499,4454407⟩,
  ⟨4212339,4454254⟩,
  ⟨4212179,4454102⟩,
  ⟨4212019,4453950⟩,
  ⟨4211859,4453798⟩,
  ⟨4211699,4453646⟩,
  ⟨4211539,4453494⟩,
  ⟨4211380,4453342⟩,
  ⟨4211220,4453190⟩,
  ⟨4211060,4453038⟩,
  ⟨4210901,4452887⟩,
  ⟨4210741,4452735⟩,
  ⟨4210581,4452583⟩,
  ⟨4210422,4452432⟩,
  ⟨4210262,4452280⟩,
  ⟨4210103,4452129⟩,
  ⟨4209944,4451977⟩,
  ⟨4209784,4451826⟩,
  ⟨4209625,4451674⟩,
  ⟨4209466,4451523⟩,
  ⟨4209307,4451372⟩,
  ⟨4209148,4451221⟩,
  ⟨4208989,4451069⟩,
  ⟨4208830,4450918⟩,
  ⟨4208671,4450767⟩,
  ⟨4208512,4450616⟩,
  ⟨4208353,4450465⟩,
  ⟨4208194,4450314⟩,
  ⟨4208035,4450163⟩
]

theorem screenA322300Block02816_02848 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02816 screenA322300Boundary02848 screenA322300Rows02816_02848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 2816 screenA322300Rows02816_02848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows02848_02880 : List CellEndpoint := [
  ⟨4207877,4450012⟩,
  ⟨4207718,4449862⟩,
  ⟨4207559,4449711⟩,
  ⟨4207401,4449560⟩,
  ⟨4207242,4449410⟩,
  ⟨4207084,4449259⟩,
  ⟨4206925,4449108⟩,
  ⟨4206767,4448958⟩,
  ⟨4206609,4448807⟩,
  ⟨4206451,4448657⟩,
  ⟨4206292,4448507⟩,
  ⟨4206134,4448356⟩,
  ⟨4205976,4448206⟩,
  ⟨4205818,4448056⟩,
  ⟨4205660,4447906⟩,
  ⟨4205502,4447756⟩,
  ⟨4205344,4447606⟩,
  ⟨4205186,4447455⟩,
  ⟨4205029,4447306⟩,
  ⟨4204871,4447156⟩,
  ⟨4204713,4447006⟩,
  ⟨4204555,4446856⟩,
  ⟨4204398,4446706⟩,
  ⟨4204240,4446556⟩,
  ⟨4204083,4446407⟩,
  ⟨4203925,4446257⟩,
  ⟨4203768,4446107⟩,
  ⟨4203611,4445958⟩,
  ⟨4203453,4445808⟩,
  ⟨4203296,4445659⟩,
  ⟨4203139,4445509⟩,
  ⟨4202982,4445360⟩
]

theorem screenA322300Block02848_02880 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02848 screenA322300Boundary02880 screenA322300Rows02848_02880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 2848 screenA322300Rows02848_02880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows02880_02912 : List CellEndpoint := [
  ⟨4202825,4445211⟩,
  ⟨4202667,4445062⟩,
  ⟨4202510,4444912⟩,
  ⟨4202354,4444763⟩,
  ⟨4202197,4444614⟩,
  ⟨4202040,4444465⟩,
  ⟨4201883,4444316⟩,
  ⟨4201726,4444167⟩,
  ⟨4201569,4444018⟩,
  ⟨4201413,4443869⟩,
  ⟨4201256,4443720⟩,
  ⟨4201100,4443571⟩,
  ⟨4200943,4443423⟩,
  ⟨4200787,4443274⟩,
  ⟨4200630,4443125⟩,
  ⟨4200474,4442977⟩,
  ⟨4200317,4442828⟩,
  ⟨4200161,4442680⟩,
  ⟨4200005,4442531⟩,
  ⟨4199849,4442383⟩,
  ⟨4199693,4442234⟩,
  ⟨4199537,4442086⟩,
  ⟨4199381,4441938⟩,
  ⟨4199225,4441790⟩,
  ⟨4199069,4441641⟩,
  ⟨4198913,4441493⟩,
  ⟨4198757,4441345⟩,
  ⟨4198601,4441197⟩,
  ⟨4198445,4441049⟩,
  ⟨4198290,4440901⟩,
  ⟨4198134,4440753⟩,
  ⟨4197978,4440605⟩
]

theorem screenA322300Block02880_02912 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02880 screenA322300Boundary02912 screenA322300Rows02880_02912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 2880 screenA322300Rows02880_02912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows02912_02944 : List CellEndpoint := [
  ⟨4197823,4440458⟩,
  ⟨4197667,4440310⟩,
  ⟨4197512,4440162⟩,
  ⟨4197357,4440014⟩,
  ⟨4197201,4439867⟩,
  ⟨4197046,4439719⟩,
  ⟨4196891,4439572⟩,
  ⟨4196735,4439424⟩,
  ⟨4196580,4439277⟩,
  ⟨4196425,4439129⟩,
  ⟨4196270,4438982⟩,
  ⟨4196115,4438835⟩,
  ⟨4195960,4438687⟩,
  ⟨4195805,4438540⟩,
  ⟨4195650,4438393⟩,
  ⟨4195495,4438246⟩,
  ⟨4195341,4438099⟩,
  ⟨4195186,4437952⟩,
  ⟨4195031,4437805⟩,
  ⟨4194877,4437658⟩,
  ⟨4194722,4437511⟩,
  ⟨4194567,4437364⟩,
  ⟨4194413,4437217⟩,
  ⟨4194258,4437071⟩,
  ⟨4194104,4436924⟩,
  ⟨4193950,4436777⟩,
  ⟨4193795,4436630⟩,
  ⟨4193641,4436484⟩,
  ⟨4193487,4436337⟩,
  ⟨4193333,4436191⟩,
  ⟨4193179,4436044⟩,
  ⟨4193025,4435898⟩
]

theorem screenA322300Block02912_02944 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02912 screenA322300Boundary02944 screenA322300Rows02912_02944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 2912 screenA322300Rows02912_02944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows02944_02976 : List CellEndpoint := [
  ⟨4192870,4435752⟩,
  ⟨4192717,4435605⟩,
  ⟨4192563,4435459⟩,
  ⟨4192409,4435313⟩,
  ⟨4192255,4435167⟩,
  ⟨4192101,4435021⟩,
  ⟨4191947,4434875⟩,
  ⟨4191794,4434729⟩,
  ⟨4191640,4434583⟩,
  ⟨4191486,4434437⟩,
  ⟨4191333,4434291⟩,
  ⟨4191179,4434145⟩,
  ⟨4191026,4433999⟩,
  ⟨4190872,4433853⟩,
  ⟨4190719,4433708⟩,
  ⟨4190566,4433562⟩,
  ⟨4190412,4433416⟩,
  ⟨4190259,4433271⟩,
  ⟨4190106,4433125⟩,
  ⟨4189953,4432980⟩,
  ⟨4189800,4432834⟩,
  ⟨4189647,4432689⟩,
  ⟨4189494,4432543⟩,
  ⟨4189341,4432398⟩,
  ⟨4189188,4432253⟩,
  ⟨4189035,4432108⟩,
  ⟨4188882,4431962⟩,
  ⟨4188730,4431817⟩,
  ⟨4188577,4431672⟩,
  ⟨4188424,4431527⟩,
  ⟨4188272,4431382⟩,
  ⟨4188119,4431237⟩
]

theorem screenA322300Block02944_02976 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02944 screenA322300Boundary02976 screenA322300Rows02944_02976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 2944 screenA322300Rows02944_02976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows02976_03008 : List CellEndpoint := [
  ⟨4187966,4431092⟩,
  ⟨4187814,4430947⟩,
  ⟨4187661,4430802⟩,
  ⟨4187509,4430658⟩,
  ⟨4187357,4430513⟩,
  ⟨4187204,4430368⟩,
  ⟨4187052,4430224⟩,
  ⟨4186900,4430079⟩,
  ⟨4186748,4429934⟩,
  ⟨4186596,4429790⟩,
  ⟨4186444,4429645⟩,
  ⟨4186292,4429501⟩,
  ⟨4186140,4429357⟩,
  ⟨4185988,4429212⟩,
  ⟨4185836,4429068⟩,
  ⟨4185684,4428924⟩,
  ⟨4185532,4428780⟩,
  ⟨4185380,4428635⟩,
  ⟨4185229,4428491⟩,
  ⟨4185077,4428347⟩,
  ⟨4184925,4428203⟩,
  ⟨4184774,4428059⟩,
  ⟨4184622,4427915⟩,
  ⟨4184471,4427771⟩,
  ⟨4184319,4427627⟩,
  ⟨4184168,4427484⟩,
  ⟨4184017,4427340⟩,
  ⟨4183865,4427196⟩,
  ⟨4183714,4427052⟩,
  ⟨4183563,4426909⟩,
  ⟨4183412,4426765⟩,
  ⟨4183261,4426622⟩
]

theorem screenA322300Block02976_03008 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02976 screenA322300Boundary03008 screenA322300Rows02976_03008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 2976 screenA322300Rows02976_03008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows03008_03040 : List CellEndpoint := [
  ⟨4183110,4426478⟩,
  ⟨4182959,4426335⟩,
  ⟨4182808,4426191⟩,
  ⟨4182657,4426048⟩,
  ⟨4182506,4425904⟩,
  ⟨4182355,4425761⟩,
  ⟨4182204,4425618⟩,
  ⟨4182053,4425475⟩,
  ⟨4181903,4425332⟩,
  ⟨4181752,4425188⟩,
  ⟨4181601,4425045⟩,
  ⟨4181451,4424902⟩,
  ⟨4181300,4424759⟩,
  ⟨4181150,4424616⟩,
  ⟨4180999,4424473⟩,
  ⟨4180849,4424331⟩,
  ⟨4180699,4424188⟩,
  ⟨4180548,4424045⟩,
  ⟨4180398,4423902⟩,
  ⟨4180248,4423760⟩,
  ⟨4180098,4423617⟩,
  ⟨4179948,4423474⟩,
  ⟨4179797,4423332⟩,
  ⟨4179647,4423189⟩,
  ⟨4179497,4423047⟩,
  ⟨4179348,4422904⟩,
  ⟨4179198,4422762⟩,
  ⟨4179048,4422620⟩,
  ⟨4178898,4422477⟩,
  ⟨4178748,4422335⟩,
  ⟨4178598,4422193⟩,
  ⟨4178449,4422051⟩
]

theorem screenA322300Block03008_03040 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03008 screenA322300Boundary03040 screenA322300Rows03008_03040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 3008 screenA322300Rows03008_03040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows03040_03072 : List CellEndpoint := [
  ⟨4178299,4421908⟩,
  ⟨4178150,4421766⟩,
  ⟨4178000,4421624⟩,
  ⟨4177850,4421482⟩,
  ⟨4177701,4421340⟩,
  ⟨4177552,4421198⟩,
  ⟨4177402,4421057⟩,
  ⟨4177253,4420915⟩,
  ⟨4177104,4420773⟩,
  ⟨4176954,4420631⟩,
  ⟨4176805,4420489⟩,
  ⟨4176656,4420348⟩,
  ⟨4176507,4420206⟩,
  ⟨4176358,4420065⟩,
  ⟨4176209,4419923⟩,
  ⟨4176060,4419781⟩,
  ⟨4175911,4419640⟩,
  ⟨4175762,4419499⟩,
  ⟨4175613,4419357⟩,
  ⟨4175464,4419216⟩,
  ⟨4175316,4419075⟩,
  ⟨4175167,4418933⟩,
  ⟨4175018,4418792⟩,
  ⟨4174870,4418651⟩,
  ⟨4174721,4418510⟩,
  ⟨4174573,4418369⟩,
  ⟨4174424,4418228⟩,
  ⟨4174276,4418087⟩,
  ⟨4174127,4417946⟩,
  ⟨4173979,4417805⟩,
  ⟨4173831,4417664⟩,
  ⟨4173682,4417523⟩
]

theorem screenA322300Block03040_03072 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03040 screenA322300Boundary03072 screenA322300Rows03040_03072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 3040 screenA322300Rows03040_03072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows02560_02624 : List CellEndpoint := screenA322300Rows02560_02592++screenA322300Rows02592_02624
theorem screenA322300Block02560_02624 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02560 screenA322300Boundary02624 screenA322300Rows02560_02624 :=
  screenA322300Block02560_02592.append screenA322300Block02592_02624

def screenA322300Rows02624_02688 : List CellEndpoint := screenA322300Rows02624_02656++screenA322300Rows02656_02688
theorem screenA322300Block02624_02688 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02624 screenA322300Boundary02688 screenA322300Rows02624_02688 :=
  screenA322300Block02624_02656.append screenA322300Block02656_02688

def screenA322300Rows02560_02688 : List CellEndpoint := screenA322300Rows02560_02624++screenA322300Rows02624_02688
theorem screenA322300Block02560_02688 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02560 screenA322300Boundary02688 screenA322300Rows02560_02688 :=
  screenA322300Block02560_02624.append screenA322300Block02624_02688

def screenA322300Rows02688_02752 : List CellEndpoint := screenA322300Rows02688_02720++screenA322300Rows02720_02752
theorem screenA322300Block02688_02752 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02688 screenA322300Boundary02752 screenA322300Rows02688_02752 :=
  screenA322300Block02688_02720.append screenA322300Block02720_02752

def screenA322300Rows02752_02816 : List CellEndpoint := screenA322300Rows02752_02784++screenA322300Rows02784_02816
theorem screenA322300Block02752_02816 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02752 screenA322300Boundary02816 screenA322300Rows02752_02816 :=
  screenA322300Block02752_02784.append screenA322300Block02784_02816

def screenA322300Rows02688_02816 : List CellEndpoint := screenA322300Rows02688_02752++screenA322300Rows02752_02816
theorem screenA322300Block02688_02816 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02688 screenA322300Boundary02816 screenA322300Rows02688_02816 :=
  screenA322300Block02688_02752.append screenA322300Block02752_02816

def screenA322300Rows02560_02816 : List CellEndpoint := screenA322300Rows02560_02688++screenA322300Rows02688_02816
theorem screenA322300Block02560_02816 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02560 screenA322300Boundary02816 screenA322300Rows02560_02816 :=
  screenA322300Block02560_02688.append screenA322300Block02688_02816

def screenA322300Rows02816_02880 : List CellEndpoint := screenA322300Rows02816_02848++screenA322300Rows02848_02880
theorem screenA322300Block02816_02880 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02816 screenA322300Boundary02880 screenA322300Rows02816_02880 :=
  screenA322300Block02816_02848.append screenA322300Block02848_02880

def screenA322300Rows02880_02944 : List CellEndpoint := screenA322300Rows02880_02912++screenA322300Rows02912_02944
theorem screenA322300Block02880_02944 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02880 screenA322300Boundary02944 screenA322300Rows02880_02944 :=
  screenA322300Block02880_02912.append screenA322300Block02912_02944

def screenA322300Rows02816_02944 : List CellEndpoint := screenA322300Rows02816_02880++screenA322300Rows02880_02944
theorem screenA322300Block02816_02944 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02816 screenA322300Boundary02944 screenA322300Rows02816_02944 :=
  screenA322300Block02816_02880.append screenA322300Block02880_02944

def screenA322300Rows02944_03008 : List CellEndpoint := screenA322300Rows02944_02976++screenA322300Rows02976_03008
theorem screenA322300Block02944_03008 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02944 screenA322300Boundary03008 screenA322300Rows02944_03008 :=
  screenA322300Block02944_02976.append screenA322300Block02976_03008

def screenA322300Rows03008_03072 : List CellEndpoint := screenA322300Rows03008_03040++screenA322300Rows03040_03072
theorem screenA322300Block03008_03072 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03008 screenA322300Boundary03072 screenA322300Rows03008_03072 :=
  screenA322300Block03008_03040.append screenA322300Block03040_03072

def screenA322300Rows02944_03072 : List CellEndpoint := screenA322300Rows02944_03008++screenA322300Rows03008_03072
theorem screenA322300Block02944_03072 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02944 screenA322300Boundary03072 screenA322300Rows02944_03072 :=
  screenA322300Block02944_03008.append screenA322300Block03008_03072

def screenA322300Rows02816_03072 : List CellEndpoint := screenA322300Rows02816_02944++screenA322300Rows02944_03072
theorem screenA322300Block02816_03072 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02816 screenA322300Boundary03072 screenA322300Rows02816_03072 :=
  screenA322300Block02816_02944.append screenA322300Block02944_03072

def screenA322300Rows02560_03072 : List CellEndpoint := screenA322300Rows02560_02816++screenA322300Rows02816_03072
theorem screenA322300Block02560_03072 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02560 screenA322300Boundary03072 screenA322300Rows02560_03072 :=
  screenA322300Block02560_02816.append screenA322300Block02816_03072

end V8.RealModel.ScreenGrid
