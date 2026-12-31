import V8Math.ScreenA104000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA104000Rows01536_01568 : List CellEndpoint := [
  ⟨4216190,4458041⟩,
  ⟨4215897,4457762⟩,
  ⟨4215603,4457483⟩,
  ⟨4215310,4457204⟩,
  ⟨4215017,4456925⟩,
  ⟨4214724,4456647⟩,
  ⟨4214432,4456369⟩,
  ⟨4214139,4456090⟩,
  ⟨4213847,4455813⟩,
  ⟨4213555,4455535⟩,
  ⟨4213263,4455257⟩,
  ⟨4212971,4454980⟩,
  ⟨4212679,4454702⟩,
  ⟨4212388,4454425⟩,
  ⟨4212097,4454148⟩,
  ⟨4211805,4453871⟩,
  ⟨4211515,4453595⟩,
  ⟨4211224,4453318⟩,
  ⟨4210933,4453042⟩,
  ⟨4210643,4452766⟩,
  ⟨4210352,4452490⟩,
  ⟨4210062,4452214⟩,
  ⟨4209772,4451938⟩,
  ⟨4209483,4451663⟩,
  ⟨4209193,4451388⟩,
  ⟨4208904,4451112⟩,
  ⟨4208614,4450837⟩,
  ⟨4208325,4450563⟩,
  ⟨4208036,4450288⟩,
  ⟨4207748,4450013⟩,
  ⟨4207459,4449739⟩,
  ⟨4207170,4449465⟩
]

theorem screenA104000Block01536_01568 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01536 screenA104000Boundary01568 screenA104000Rows01536_01568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 1536 screenA104000Rows01536_01568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows01568_01600 : List CellEndpoint := [
  ⟨4206882,4449191⟩,
  ⟨4206594,4448917⟩,
  ⟨4206306,4448643⟩,
  ⟨4206018,4448369⟩,
  ⟨4205731,4448096⟩,
  ⟨4205443,4447823⟩,
  ⟨4205156,4447550⟩,
  ⟨4204869,4447277⟩,
  ⟨4204582,4447004⟩,
  ⟨4204295,4446731⟩,
  ⟨4204009,4446459⟩,
  ⟨4203722,4446186⟩,
  ⟨4203436,4445914⟩,
  ⟨4203150,4445642⟩,
  ⟨4202864,4445370⟩,
  ⟨4202578,4445099⟩,
  ⟨4202292,4444827⟩,
  ⟨4202007,4444556⟩,
  ⟨4201722,4444285⟩,
  ⟨4201436,4444014⟩,
  ⟨4201151,4443743⟩,
  ⟨4200867,4443472⟩,
  ⟨4200582,4443201⟩,
  ⟨4200297,4442931⟩,
  ⟨4200013,4442661⟩,
  ⟨4199729,4442390⟩,
  ⟨4199445,4442120⟩,
  ⟨4199161,4441851⟩,
  ⟨4198877,4441581⟩,
  ⟨4198594,4441311⟩,
  ⟨4198310,4441042⟩,
  ⟨4198027,4440773⟩
]

theorem screenA104000Block01568_01600 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01568 screenA104000Boundary01600 screenA104000Rows01568_01600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 1568 screenA104000Rows01568_01600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows01600_01632 : List CellEndpoint := [
  ⟨4197744,4440504⟩,
  ⟨4197461,4440235⟩,
  ⟨4197178,4439966⟩,
  ⟨4196896,4439698⟩,
  ⟨4196613,4439429⟩,
  ⟨4196331,4439161⟩,
  ⟨4196049,4438893⟩,
  ⟨4195767,4438625⟩,
  ⟨4195485,4438357⟩,
  ⟨4195204,4438089⟩,
  ⟨4194922,4437822⟩,
  ⟨4194641,4437554⟩,
  ⟨4194360,4437287⟩,
  ⟨4194079,4437020⟩,
  ⟨4193798,4436753⟩,
  ⟨4193517,4436486⟩,
  ⟨4193237,4436220⟩,
  ⟨4192956,4435953⟩,
  ⟨4192676,4435687⟩,
  ⟨4192396,4435421⟩,
  ⟨4192116,4435155⟩,
  ⟨4191836,4434889⟩,
  ⟨4191557,4434623⟩,
  ⟨4191277,4434357⟩,
  ⟨4190998,4434092⟩,
  ⟨4190719,4433827⟩,
  ⟨4190440,4433562⟩,
  ⟨4190161,4433297⟩,
  ⟨4189882,4433032⟩,
  ⟨4189604,4432767⟩,
  ⟨4189325,4432502⟩,
  ⟨4189047,4432238⟩
]

theorem screenA104000Block01600_01632 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01600 screenA104000Boundary01632 screenA104000Rows01600_01632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 1600 screenA104000Rows01600_01632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows01632_01664 : List CellEndpoint := [
  ⟨4188769,4431974⟩,
  ⟨4188491,4431710⟩,
  ⟨4188214,4431446⟩,
  ⟨4187936,4431182⟩,
  ⟨4187658,4430918⟩,
  ⟨4187381,4430655⟩,
  ⟨4187104,4430391⟩,
  ⟨4186827,4430128⟩,
  ⟨4186550,4429865⟩,
  ⟨4186274,4429602⟩,
  ⟨4185997,4429339⟩,
  ⟨4185721,4429077⟩,
  ⟨4185444,4428814⟩,
  ⟨4185168,4428552⟩,
  ⟨4184892,4428290⟩,
  ⟨4184617,4428028⟩,
  ⟨4184341,4427766⟩,
  ⟨4184066,4427504⟩,
  ⟨4183790,4427242⟩,
  ⟨4183515,4426981⟩,
  ⟨4183240,4426720⟩,
  ⟨4182965,4426458⟩,
  ⟨4182690,4426197⟩,
  ⟨4182416,4425936⟩,
  ⟨4182141,4425676⟩,
  ⟨4181867,4425415⟩,
  ⟨4181593,4425155⟩,
  ⟨4181319,4424894⟩,
  ⟨4181045,4424634⟩,
  ⟨4180772,4424374⟩,
  ⟨4180498,4424114⟩,
  ⟨4180225,4423854⟩
]

theorem screenA104000Block01632_01664 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01632 screenA104000Boundary01664 screenA104000Rows01632_01664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 1632 screenA104000Rows01632_01664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows01664_01696 : List CellEndpoint := [
  ⟨4179951,4423595⟩,
  ⟨4179678,4423335⟩,
  ⟨4179405,4423076⟩,
  ⟨4179133,4422817⟩,
  ⟨4178860,4422558⟩,
  ⟨4178588,4422299⟩,
  ⟨4178315,4422040⟩,
  ⟨4178043,4421782⟩,
  ⟨4177771,4421523⟩,
  ⟨4177499,4421265⟩,
  ⟨4177227,4421006⟩,
  ⟨4176956,4420748⟩,
  ⟨4176684,4420490⟩,
  ⟨4176413,4420233⟩,
  ⟨4176142,4419975⟩,
  ⟨4175871,4419718⟩,
  ⟨4175600,4419460⟩,
  ⟨4175329,4419203⟩,
  ⟨4175058,4418946⟩,
  ⟨4174788,4418689⟩,
  ⟨4174518,4418432⟩,
  ⟨4174247,4418175⟩,
  ⟨4173977,4417919⟩,
  ⟨4173708,4417663⟩,
  ⟨4173438,4417406⟩,
  ⟨4173168,4417150⟩,
  ⟨4172899,4416894⟩,
  ⟨4172629,4416638⟩,
  ⟨4172360,4416383⟩,
  ⟨4172091,4416127⟩,
  ⟨4171822,4415872⟩,
  ⟨4171554,4415616⟩
]

theorem screenA104000Block01664_01696 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01664 screenA104000Boundary01696 screenA104000Rows01664_01696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 1664 screenA104000Rows01664_01696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows01696_01728 : List CellEndpoint := [
  ⟨4171285,4415361⟩,
  ⟨4171017,4415106⟩,
  ⟨4170748,4414851⟩,
  ⟨4170480,4414597⟩,
  ⟨4170212,4414342⟩,
  ⟨4169944,4414088⟩,
  ⟨4169677,4413833⟩,
  ⟨4169409,4413579⟩,
  ⟨4169142,4413325⟩,
  ⟨4168874,4413071⟩,
  ⟨4168607,4412817⟩,
  ⟨4168340,4412564⟩,
  ⟨4168073,4412310⟩,
  ⟨4167806,4412057⟩,
  ⟨4167540,4411803⟩,
  ⟨4167273,4411550⟩,
  ⟨4167007,4411297⟩,
  ⟨4166741,4411045⟩,
  ⟨4166475,4410792⟩,
  ⟨4166209,4410539⟩,
  ⟨4165943,4410287⟩,
  ⟨4165678,4410035⟩,
  ⟨4165412,4409782⟩,
  ⟨4165147,4409530⟩,
  ⟨4164881,4409278⟩,
  ⟨4164616,4409027⟩,
  ⟨4164351,4408775⟩,
  ⟨4164087,4408523⟩,
  ⟨4163822,4408272⟩,
  ⟨4163558,4408021⟩,
  ⟨4163293,4407770⟩,
  ⟨4163029,4407519⟩
]

theorem screenA104000Block01696_01728 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01696 screenA104000Boundary01728 screenA104000Rows01696_01728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 1696 screenA104000Rows01696_01728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows01728_01760 : List CellEndpoint := [
  ⟨4162765,4407268⟩,
  ⟨4162501,4407017⟩,
  ⟨4162237,4406767⟩,
  ⟨4161973,4406516⟩,
  ⟨4161710,4406266⟩,
  ⟨4161446,4406016⟩,
  ⟨4161183,4405766⟩,
  ⟨4160920,4405516⟩,
  ⟨4160657,4405266⟩,
  ⟨4160394,4405016⟩,
  ⟨4160131,4404767⟩,
  ⟨4159869,4404517⟩,
  ⟨4159606,4404268⟩,
  ⟨4159344,4404019⟩,
  ⟨4159082,4403770⟩,
  ⟨4158820,4403521⟩,
  ⟨4158558,4403272⟩,
  ⟨4158296,4403024⟩,
  ⟨4158034,4402775⟩,
  ⟨4157773,4402527⟩,
  ⟨4157511,4402279⟩,
  ⟨4157250,4402030⟩,
  ⟨4156989,4401782⟩,
  ⟨4156728,4401535⟩,
  ⟨4156467,4401287⟩,
  ⟨4156206,4401039⟩,
  ⟨4155946,4400792⟩,
  ⟨4155685,4400545⟩,
  ⟨4155425,4400297⟩,
  ⟨4155165,4400050⟩,
  ⟨4154905,4399803⟩,
  ⟨4154645,4399556⟩
]

theorem screenA104000Block01728_01760 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01728 screenA104000Boundary01760 screenA104000Rows01728_01760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 1728 screenA104000Rows01728_01760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows01760_01792 : List CellEndpoint := [
  ⟨4154385,4399310⟩,
  ⟨4154126,4399063⟩,
  ⟨4153866,4398817⟩,
  ⟨4153607,4398570⟩,
  ⟨4153347,4398324⟩,
  ⟨4153088,4398078⟩,
  ⟨4152829,4397832⟩,
  ⟨4152571,4397587⟩,
  ⟨4152312,4397341⟩,
  ⟨4152053,4397095⟩,
  ⟨4151795,4396850⟩,
  ⟨4151536,4396605⟩,
  ⟨4151278,4396359⟩,
  ⟨4151020,4396114⟩,
  ⟨4150762,4395869⟩,
  ⟨4150504,4395625⟩,
  ⟨4150247,4395380⟩,
  ⟨4149989,4395135⟩,
  ⟨4149732,4394891⟩,
  ⟨4149475,4394647⟩,
  ⟨4149217,4394403⟩,
  ⟨4148960,4394159⟩,
  ⟨4148703,4393915⟩,
  ⟨4148447,4393671⟩,
  ⟨4148190,4393427⟩,
  ⟨4147934,4393184⟩,
  ⟨4147677,4392940⟩,
  ⟨4147421,4392697⟩,
  ⟨4147165,4392454⟩,
  ⟨4146909,4392211⟩,
  ⟨4146653,4391968⟩,
  ⟨4146397,4391725⟩
]

theorem screenA104000Block01760_01792 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01760 screenA104000Boundary01792 screenA104000Rows01760_01792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 1760 screenA104000Rows01760_01792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows01792_01824 : List CellEndpoint := [
  ⟨4146142,4391482⟩,
  ⟨4145886,4391240⟩,
  ⟨4145631,4390997⟩,
  ⟨4145376,4390755⟩,
  ⟨4145121,4390513⟩,
  ⟨4144866,4390271⟩,
  ⟨4144611,4390029⟩,
  ⟨4144356,4389787⟩,
  ⟨4144101,4389545⟩,
  ⟨4143847,4389304⟩,
  ⟨4143593,4389062⟩,
  ⟨4143338,4388821⟩,
  ⟨4143084,4388580⟩,
  ⟨4142830,4388339⟩,
  ⟨4142577,4388098⟩,
  ⟨4142323,4387857⟩,
  ⟨4142069,4387616⟩,
  ⟨4141816,4387375⟩,
  ⟨4141563,4387135⟩,
  ⟨4141309,4386895⟩,
  ⟨4141056,4386654⟩,
  ⟨4140803,4386414⟩,
  ⟨4140551,4386174⟩,
  ⟨4140298,4385934⟩,
  ⟨4140045,4385695⟩,
  ⟨4139793,4385455⟩,
  ⟨4139541,4385215⟩,
  ⟨4139288,4384976⟩,
  ⟨4139036,4384737⟩,
  ⟨4138784,4384498⟩,
  ⟨4138533,4384258⟩,
  ⟨4138281,4384020⟩
]

theorem screenA104000Block01792_01824 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01792 screenA104000Boundary01824 screenA104000Rows01792_01824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 1792 screenA104000Rows01792_01824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows01824_01856 : List CellEndpoint := [
  ⟨4138029,4383781⟩,
  ⟨4137778,4383542⟩,
  ⟨4137527,4383303⟩,
  ⟨4137275,4383065⟩,
  ⟨4137024,4382827⟩,
  ⟨4136773,4382588⟩,
  ⟨4136523,4382350⟩,
  ⟨4136272,4382112⟩,
  ⟨4136021,4381875⟩,
  ⟨4135771,4381637⟩,
  ⟨4135521,4381399⟩,
  ⟨4135270,4381162⟩,
  ⟨4135020,4380924⟩,
  ⟨4134770,4380687⟩,
  ⟨4134520,4380450⟩,
  ⟨4134271,4380213⟩,
  ⟨4134021,4379976⟩,
  ⟨4133772,4379739⟩,
  ⟨4133522,4379502⟩,
  ⟨4133273,4379266⟩,
  ⟨4133024,4379029⟩,
  ⟨4132775,4378793⟩,
  ⟨4132526,4378557⟩,
  ⟨4132277,4378321⟩,
  ⟨4132029,4378085⟩,
  ⟨4131780,4377849⟩,
  ⟨4131532,4377613⟩,
  ⟨4131284,4377378⟩,
  ⟨4131035,4377142⟩,
  ⟨4130787,4376907⟩,
  ⟨4130539,4376671⟩,
  ⟨4130292,4376436⟩
]

theorem screenA104000Block01824_01856 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01824 screenA104000Boundary01856 screenA104000Rows01824_01856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 1824 screenA104000Rows01824_01856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows01856_01888 : List CellEndpoint := [
  ⟨4130044,4376201⟩,
  ⟨4129796,4375966⟩,
  ⟨4129549,4375731⟩,
  ⟨4129302,4375497⟩,
  ⟨4129055,4375262⟩,
  ⟨4128807,4375028⟩,
  ⟨4128561,4374793⟩,
  ⟨4128314,4374559⟩,
  ⟨4128067,4374325⟩,
  ⟨4127820,4374091⟩,
  ⟨4127574,4373857⟩,
  ⟨4127328,4373623⟩,
  ⟨4127081,4373389⟩,
  ⟨4126835,4373156⟩,
  ⟨4126589,4372922⟩,
  ⟨4126343,4372689⟩,
  ⟨4126098,4372456⟩,
  ⟨4125852,4372223⟩,
  ⟨4125606,4371990⟩,
  ⟨4125361,4371757⟩,
  ⟨4125116,4371524⟩,
  ⟨4124871,4371291⟩,
  ⟨4124626,4371059⟩,
  ⟨4124381,4370826⟩,
  ⟨4124136,4370594⟩,
  ⟨4123891,4370362⟩,
  ⟨4123646,4370130⟩,
  ⟨4123402,4369898⟩,
  ⟨4123158,4369666⟩,
  ⟨4122913,4369434⟩,
  ⟨4122669,4369202⟩,
  ⟨4122425,4368971⟩
]

theorem screenA104000Block01856_01888 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01856 screenA104000Boundary01888 screenA104000Rows01856_01888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 1856 screenA104000Rows01856_01888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows01888_01920 : List CellEndpoint := [
  ⟨4122181,4368739⟩,
  ⟨4121938,4368508⟩,
  ⟨4121694,4368277⟩,
  ⟨4121450,4368046⟩,
  ⟨4121207,4367815⟩,
  ⟨4120964,4367584⟩,
  ⟨4120721,4367353⟩,
  ⟨4120477,4367122⟩,
  ⟨4120234,4366892⟩,
  ⟨4119992,4366661⟩,
  ⟨4119749,4366431⟩,
  ⟨4119506,4366201⟩,
  ⟨4119264,4365971⟩,
  ⟨4119021,4365741⟩,
  ⟨4118779,4365511⟩,
  ⟨4118537,4365281⟩,
  ⟨4118295,4365051⟩,
  ⟨4118053,4364822⟩,
  ⟨4117811,4364592⟩,
  ⟨4117569,4364363⟩,
  ⟨4117328,4364134⟩,
  ⟨4117086,4363905⟩,
  ⟨4116845,4363676⟩,
  ⟨4116604,4363447⟩,
  ⟨4116363,4363218⟩,
  ⟨4116122,4362989⟩,
  ⟨4115881,4362761⟩,
  ⟨4115640,4362532⟩,
  ⟨4115399,4362304⟩,
  ⟨4115159,4362076⟩,
  ⟨4114918,4361847⟩,
  ⟨4114678,4361619⟩
]

theorem screenA104000Block01888_01920 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01888 screenA104000Boundary01920 screenA104000Rows01888_01920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 1888 screenA104000Rows01888_01920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows01920_01952 : List CellEndpoint := [
  ⟨4114438,4361392⟩,
  ⟨4114198,4361164⟩,
  ⟨4113957,4360936⟩,
  ⟨4113718,4360708⟩,
  ⟨4113478,4360481⟩,
  ⟨4113238,4360253⟩,
  ⟨4112999,4360026⟩,
  ⟨4112759,4359799⟩,
  ⟨4112520,4359572⟩,
  ⟨4112281,4359345⟩,
  ⟨4112041,4359118⟩,
  ⟨4111802,4358891⟩,
  ⟨4111564,4358665⟩,
  ⟨4111325,4358438⟩,
  ⟨4111086,4358212⟩,
  ⟨4110848,4357985⟩,
  ⟨4110609,4357759⟩,
  ⟨4110371,4357533⟩,
  ⟨4110133,4357307⟩,
  ⟨4109894,4357081⟩,
  ⟨4109656,4356855⟩,
  ⟨4109419,4356630⟩,
  ⟨4109181,4356404⟩,
  ⟨4108943,4356179⟩,
  ⟨4108705,4355953⟩,
  ⟨4108468,4355728⟩,
  ⟨4108231,4355503⟩,
  ⟨4107993,4355278⟩,
  ⟨4107756,4355053⟩,
  ⟨4107519,4354828⟩,
  ⟨4107282,4354603⟩,
  ⟨4107046,4354379⟩
]

theorem screenA104000Block01920_01952 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01920 screenA104000Boundary01952 screenA104000Rows01920_01952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 1920 screenA104000Rows01920_01952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows01952_01984 : List CellEndpoint := [
  ⟨4106809,4354154⟩,
  ⟨4106572,4353930⟩,
  ⟨4106336,4353705⟩,
  ⟨4106099,4353481⟩,
  ⟨4105863,4353257⟩,
  ⟨4105627,4353033⟩,
  ⟨4105391,4352809⟩,
  ⟨4105155,4352585⟩,
  ⟨4104919,4352362⟩,
  ⟨4104683,4352138⟩,
  ⟨4104448,4351915⟩,
  ⟨4104212,4351691⟩,
  ⟨4103977,4351468⟩,
  ⟨4103742,4351245⟩,
  ⟨4103507,4351022⟩,
  ⟨4103271,4350799⟩,
  ⟨4103036,4350576⟩,
  ⟨4102802,4350353⟩,
  ⟨4102567,4350130⟩,
  ⟨4102332,4349908⟩,
  ⟨4102098,4349685⟩,
  ⟨4101863,4349463⟩,
  ⟨4101629,4349241⟩,
  ⟨4101395,4349019⟩,
  ⟨4101161,4348796⟩,
  ⟨4100927,4348574⟩,
  ⟨4100693,4348353⟩,
  ⟨4100459,4348131⟩,
  ⟨4100225,4347909⟩,
  ⟨4099992,4347688⟩,
  ⟨4099758,4347466⟩,
  ⟨4099525,4347245⟩
]

theorem screenA104000Block01952_01984 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01952 screenA104000Boundary01984 screenA104000Rows01952_01984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 1952 screenA104000Rows01952_01984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows01984_02016 : List CellEndpoint := [
  ⟨4099292,4347024⟩,
  ⟨4099058,4346803⟩,
  ⟨4098825,4346581⟩,
  ⟨4098592,4346361⟩,
  ⟨4098360,4346140⟩,
  ⟨4098127,4345919⟩,
  ⟨4097894,4345698⟩,
  ⟨4097662,4345478⟩,
  ⟨4097429,4345257⟩,
  ⟨4097197,4345037⟩,
  ⟨4096965,4344817⟩,
  ⟨4096733,4344597⟩,
  ⟨4096501,4344377⟩,
  ⟨4096269,4344157⟩,
  ⟨4096037,4343937⟩,
  ⟨4095805,4343717⟩,
  ⟨4095574,4343498⟩,
  ⟨4095342,4343278⟩,
  ⟨4095111,4343059⟩,
  ⟨4094879,4342839⟩,
  ⟨4094648,4342620⟩,
  ⟨4094417,4342401⟩,
  ⟨4094186,4342182⟩,
  ⟨4093955,4341963⟩,
  ⟨4093725,4341744⟩,
  ⟨4093494,4341525⟩,
  ⟨4093263,4341307⟩,
  ⟨4093033,4341088⟩,
  ⟨4092803,4340870⟩,
  ⟨4092572,4340651⟩,
  ⟨4092342,4340433⟩,
  ⟨4092112,4340215⟩
]

theorem screenA104000Block01984_02016 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01984 screenA104000Boundary02016 screenA104000Rows01984_02016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 1984 screenA104000Rows01984_02016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows02016_02048 : List CellEndpoint := [
  ⟨4091882,4339997⟩,
  ⟨4091652,4339779⟩,
  ⟨4091423,4339561⟩,
  ⟨4091193,4339343⟩,
  ⟨4090963,4339126⟩,
  ⟨4090734,4338908⟩,
  ⟨4090505,4338691⟩,
  ⟨4090275,4338473⟩,
  ⟨4090046,4338256⟩,
  ⟨4089817,4338039⟩,
  ⟨4089588,4337822⟩,
  ⟨4089360,4337605⟩,
  ⟨4089131,4337388⟩,
  ⟨4088902,4337171⟩,
  ⟨4088674,4336954⟩,
  ⟨4088445,4336738⟩,
  ⟨4088217,4336521⟩,
  ⟨4087989,4336305⟩,
  ⟨4087761,4336089⟩,
  ⟨4087533,4335872⟩,
  ⟨4087305,4335656⟩,
  ⟨4087077,4335440⟩,
  ⟨4086849,4335224⟩,
  ⟨4086622,4335009⟩,
  ⟨4086394,4334793⟩,
  ⟨4086167,4334577⟩,
  ⟨4085939,4334362⟩,
  ⟨4085712,4334146⟩,
  ⟨4085485,4333931⟩,
  ⟨4085258,4333716⟩,
  ⟨4085031,4333501⟩,
  ⟨4084804,4333285⟩
]

theorem screenA104000Block02016_02048 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02016 screenA104000Boundary02048 screenA104000Rows02016_02048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 2016 screenA104000Rows02016_02048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows01536_01600 : List CellEndpoint := screenA104000Rows01536_01568++screenA104000Rows01568_01600
theorem screenA104000Block01536_01600 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01536 screenA104000Boundary01600 screenA104000Rows01536_01600 :=
  screenA104000Block01536_01568.append screenA104000Block01568_01600

def screenA104000Rows01600_01664 : List CellEndpoint := screenA104000Rows01600_01632++screenA104000Rows01632_01664
theorem screenA104000Block01600_01664 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01600 screenA104000Boundary01664 screenA104000Rows01600_01664 :=
  screenA104000Block01600_01632.append screenA104000Block01632_01664

def screenA104000Rows01536_01664 : List CellEndpoint := screenA104000Rows01536_01600++screenA104000Rows01600_01664
theorem screenA104000Block01536_01664 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01536 screenA104000Boundary01664 screenA104000Rows01536_01664 :=
  screenA104000Block01536_01600.append screenA104000Block01600_01664

def screenA104000Rows01664_01728 : List CellEndpoint := screenA104000Rows01664_01696++screenA104000Rows01696_01728
theorem screenA104000Block01664_01728 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01664 screenA104000Boundary01728 screenA104000Rows01664_01728 :=
  screenA104000Block01664_01696.append screenA104000Block01696_01728

def screenA104000Rows01728_01792 : List CellEndpoint := screenA104000Rows01728_01760++screenA104000Rows01760_01792
theorem screenA104000Block01728_01792 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01728 screenA104000Boundary01792 screenA104000Rows01728_01792 :=
  screenA104000Block01728_01760.append screenA104000Block01760_01792

def screenA104000Rows01664_01792 : List CellEndpoint := screenA104000Rows01664_01728++screenA104000Rows01728_01792
theorem screenA104000Block01664_01792 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01664 screenA104000Boundary01792 screenA104000Rows01664_01792 :=
  screenA104000Block01664_01728.append screenA104000Block01728_01792

def screenA104000Rows01536_01792 : List CellEndpoint := screenA104000Rows01536_01664++screenA104000Rows01664_01792
theorem screenA104000Block01536_01792 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01536 screenA104000Boundary01792 screenA104000Rows01536_01792 :=
  screenA104000Block01536_01664.append screenA104000Block01664_01792

def screenA104000Rows01792_01856 : List CellEndpoint := screenA104000Rows01792_01824++screenA104000Rows01824_01856
theorem screenA104000Block01792_01856 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01792 screenA104000Boundary01856 screenA104000Rows01792_01856 :=
  screenA104000Block01792_01824.append screenA104000Block01824_01856

def screenA104000Rows01856_01920 : List CellEndpoint := screenA104000Rows01856_01888++screenA104000Rows01888_01920
theorem screenA104000Block01856_01920 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01856 screenA104000Boundary01920 screenA104000Rows01856_01920 :=
  screenA104000Block01856_01888.append screenA104000Block01888_01920

def screenA104000Rows01792_01920 : List CellEndpoint := screenA104000Rows01792_01856++screenA104000Rows01856_01920
theorem screenA104000Block01792_01920 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01792 screenA104000Boundary01920 screenA104000Rows01792_01920 :=
  screenA104000Block01792_01856.append screenA104000Block01856_01920

def screenA104000Rows01920_01984 : List CellEndpoint := screenA104000Rows01920_01952++screenA104000Rows01952_01984
theorem screenA104000Block01920_01984 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01920 screenA104000Boundary01984 screenA104000Rows01920_01984 :=
  screenA104000Block01920_01952.append screenA104000Block01952_01984

def screenA104000Rows01984_02048 : List CellEndpoint := screenA104000Rows01984_02016++screenA104000Rows02016_02048
theorem screenA104000Block01984_02048 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01984 screenA104000Boundary02048 screenA104000Rows01984_02048 :=
  screenA104000Block01984_02016.append screenA104000Block02016_02048

def screenA104000Rows01920_02048 : List CellEndpoint := screenA104000Rows01920_01984++screenA104000Rows01984_02048
theorem screenA104000Block01920_02048 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01920 screenA104000Boundary02048 screenA104000Rows01920_02048 :=
  screenA104000Block01920_01984.append screenA104000Block01984_02048

def screenA104000Rows01792_02048 : List CellEndpoint := screenA104000Rows01792_01920++screenA104000Rows01920_02048
theorem screenA104000Block01792_02048 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01792 screenA104000Boundary02048 screenA104000Rows01792_02048 :=
  screenA104000Block01792_01920.append screenA104000Block01920_02048

def screenA104000Rows01536_02048 : List CellEndpoint := screenA104000Rows01536_01792++screenA104000Rows01792_02048
theorem screenA104000Block01536_02048 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01536 screenA104000Boundary02048 screenA104000Rows01536_02048 :=
  screenA104000Block01536_01792.append screenA104000Block01792_02048

end V8.RealModel.ScreenGrid
