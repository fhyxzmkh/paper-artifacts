import V8Math.ScreenA111900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA111900Rows01536_01568 : List CellEndpoint := [
  ⟨4233089,4474102⟩,
  ⟨4232797,4473824⟩,
  ⟨4232504,4473546⟩,
  ⟨4232212,4473268⟩,
  ⟨4231920,4472991⟩,
  ⟨4231629,4472713⟩,
  ⟨4231337,4472436⟩,
  ⟨4231046,4472158⟩,
  ⟨4230754,4471881⟩,
  ⟨4230463,4471605⟩,
  ⟨4230172,4471328⟩,
  ⟨4229882,4471051⟩,
  ⟨4229591,4470775⟩,
  ⟨4229301,4470499⟩,
  ⟨4229011,4470223⟩,
  ⟨4228720,4469947⟩,
  ⟨4228431,4469671⟩,
  ⟨4228141,4469396⟩,
  ⟨4227851,4469120⟩,
  ⟨4227562,4468845⟩,
  ⟨4227273,4468570⟩,
  ⟨4226984,4468295⟩,
  ⟨4226695,4468020⟩,
  ⟨4226406,4467746⟩,
  ⟨4226118,4467471⟩,
  ⟨4225829,4467197⟩,
  ⟨4225541,4466923⟩,
  ⟨4225253,4466649⟩,
  ⟨4224965,4466375⟩,
  ⟨4224677,4466101⟩,
  ⟨4224390,4465828⟩,
  ⟨4224102,4465555⟩
]

theorem screenA111900Block01536_01568 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01536 screenA111900Boundary01568 screenA111900Rows01536_01568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 1536 screenA111900Rows01536_01568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows01568_01600 : List CellEndpoint := [
  ⟨4223815,4465282⟩,
  ⟨4223528,4465009⟩,
  ⟨4223241,4464736⟩,
  ⟨4222955,4464463⟩,
  ⟨4222668,4464190⟩,
  ⟨4222382,4463918⟩,
  ⟨4222095,4463646⟩,
  ⟨4221809,4463374⟩,
  ⟨4221523,4463102⟩,
  ⟨4221238,4462830⟩,
  ⟨4220952,4462559⟩,
  ⟨4220667,4462287⟩,
  ⟨4220381,4462016⟩,
  ⟨4220096,4461745⟩,
  ⟨4219811,4461474⟩,
  ⟨4219527,4461203⟩,
  ⟨4219242,4460933⟩,
  ⟨4218958,4460662⟩,
  ⟨4218673,4460392⟩,
  ⟨4218389,4460122⟩,
  ⟨4218105,4459852⟩,
  ⟨4217822,4459582⟩,
  ⟨4217538,4459312⟩,
  ⟨4217254,4459042⟩,
  ⟨4216971,4458773⟩,
  ⟨4216688,4458504⟩,
  ⟨4216405,4458235⟩,
  ⟨4216122,4457966⟩,
  ⟨4215840,4457697⟩,
  ⟨4215557,4457428⟩,
  ⟨4215275,4457160⟩,
  ⟨4214992,4456892⟩
]

theorem screenA111900Block01568_01600 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01568 screenA111900Boundary01600 screenA111900Rows01568_01600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 1568 screenA111900Rows01568_01600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows01600_01632 : List CellEndpoint := [
  ⟨4214710,4456623⟩,
  ⟨4214429,4456355⟩,
  ⟨4214147,4456088⟩,
  ⟨4213865,4455820⟩,
  ⟨4213584,4455552⟩,
  ⟨4213303,4455285⟩,
  ⟨4213022,4455018⟩,
  ⟨4212741,4454751⟩,
  ⟨4212460,4454484⟩,
  ⟨4212179,4454217⟩,
  ⟨4211899,4453950⟩,
  ⟨4211619,4453684⟩,
  ⟨4211338,4453417⟩,
  ⟨4211059,4453151⟩,
  ⟨4210779,4452885⟩,
  ⟨4210499,4452619⟩,
  ⟨4210220,4452353⟩,
  ⟨4209940,4452088⟩,
  ⟨4209661,4451822⟩,
  ⟨4209382,4451557⟩,
  ⟨4209103,4451292⟩,
  ⟨4208824,4451027⟩,
  ⟨4208546,4450762⟩,
  ⟨4208267,4450497⟩,
  ⟨4207989,4450233⟩,
  ⟨4207711,4449968⟩,
  ⟨4207433,4449704⟩,
  ⟨4207155,4449440⟩,
  ⟨4206878,4449176⟩,
  ⟨4206600,4448912⟩,
  ⟨4206323,4448649⟩,
  ⟨4206046,4448385⟩
]

theorem screenA111900Block01600_01632 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01600 screenA111900Boundary01632 screenA111900Rows01600_01632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 1600 screenA111900Rows01600_01632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows01632_01664 : List CellEndpoint := [
  ⟨4205769,4448122⟩,
  ⟨4205492,4447859⟩,
  ⟨4205215,4447596⟩,
  ⟨4204938,4447333⟩,
  ⟨4204662,4447070⟩,
  ⟨4204386,4446807⟩,
  ⟨4204110,4446545⟩,
  ⟨4203834,4446282⟩,
  ⟨4203558,4446020⟩,
  ⟨4203282,4445758⟩,
  ⟨4203007,4445496⟩,
  ⟨4202731,4445234⟩,
  ⟨4202456,4444973⟩,
  ⟨4202181,4444711⟩,
  ⟨4201906,4444450⟩,
  ⟨4201631,4444189⟩,
  ⟨4201357,4443928⟩,
  ⟨4201082,4443667⟩,
  ⟨4200808,4443406⟩,
  ⟨4200534,4443146⟩,
  ⟨4200260,4442885⟩,
  ⟨4199986,4442625⟩,
  ⟨4199712,4442365⟩,
  ⟨4199439,4442105⟩,
  ⟨4199165,4441845⟩,
  ⟨4198892,4441585⟩,
  ⟨4198619,4441325⟩,
  ⟨4198346,4441066⟩,
  ⟨4198073,4440807⟩,
  ⟨4197800,4440547⟩,
  ⟨4197528,4440288⟩,
  ⟨4197256,4440030⟩
]

theorem screenA111900Block01632_01664 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01632 screenA111900Boundary01664 screenA111900Rows01632_01664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 1632 screenA111900Rows01632_01664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows01664_01696 : List CellEndpoint := [
  ⟨4196983,4439771⟩,
  ⟨4196711,4439512⟩,
  ⟨4196439,4439254⟩,
  ⟨4196167,4438995⟩,
  ⟨4195896,4438737⟩,
  ⟨4195624,4438479⟩,
  ⟨4195353,4438221⟩,
  ⟨4195082,4437964⟩,
  ⟨4194811,4437706⟩,
  ⟨4194540,4437448⟩,
  ⟨4194269,4437191⟩,
  ⟨4193998,4436934⟩,
  ⟨4193728,4436677⟩,
  ⟨4193458,4436420⟩,
  ⟨4193188,4436163⟩,
  ⟨4192918,4435907⟩,
  ⟨4192648,4435650⟩,
  ⟨4192378,4435394⟩,
  ⟨4192108,4435137⟩,
  ⟨4191839,4434881⟩,
  ⟨4191570,4434625⟩,
  ⟨4191300,4434370⟩,
  ⟨4191031,4434114⟩,
  ⟨4190762,4433858⟩,
  ⟨4190494,4433603⟩,
  ⟨4190225,4433348⟩,
  ⟨4189957,4433093⟩,
  ⟨4189688,4432838⟩,
  ⟨4189420,4432583⟩,
  ⟨4189152,4432328⟩,
  ⟨4188884,4432074⟩,
  ⟨4188617,4431819⟩
]

theorem screenA111900Block01664_01696 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01664 screenA111900Boundary01696 screenA111900Rows01664_01696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 1664 screenA111900Rows01664_01696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows01696_01728 : List CellEndpoint := [
  ⟨4188349,4431565⟩,
  ⟨4188082,4431311⟩,
  ⟨4187814,4431057⟩,
  ⟨4187547,4430803⟩,
  ⟨4187280,4430549⟩,
  ⟨4187013,4430295⟩,
  ⟨4186746,4430042⟩,
  ⟨4186480,4429789⟩,
  ⟨4186213,4429535⟩,
  ⟨4185947,4429282⟩,
  ⟨4185681,4429029⟩,
  ⟨4185415,4428777⟩,
  ⟨4185149,4428524⟩,
  ⟨4184883,4428271⟩,
  ⟨4184618,4428019⟩,
  ⟨4184352,4427767⟩,
  ⟨4184087,4427515⟩,
  ⟨4183822,4427263⟩,
  ⟨4183557,4427011⟩,
  ⟨4183292,4426759⟩,
  ⟨4183027,4426507⟩,
  ⟨4182762,4426256⟩,
  ⟨4182498,4426005⟩,
  ⟨4182233,4425753⟩,
  ⟨4181969,4425502⟩,
  ⟨4181705,4425251⟩,
  ⟨4181441,4425001⟩,
  ⟨4181177,4424750⟩,
  ⟨4180914,4424499⟩,
  ⟨4180650,4424249⟩,
  ⟨4180387,4423999⟩,
  ⟨4180123,4423749⟩
]

theorem screenA111900Block01696_01728 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01696 screenA111900Boundary01728 screenA111900Rows01696_01728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 1696 screenA111900Rows01696_01728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows01728_01760 : List CellEndpoint := [
  ⟨4179860,4423499⟩,
  ⟨4179597,4423249⟩,
  ⟨4179334,4422999⟩,
  ⟨4179072,4422749⟩,
  ⟨4178809,4422500⟩,
  ⟨4178547,4422251⟩,
  ⟨4178284,4422001⟩,
  ⟨4178022,4421752⟩,
  ⟨4177760,4421503⟩,
  ⟨4177498,4421255⟩,
  ⟨4177237,4421006⟩,
  ⟨4176975,4420757⟩,
  ⟨4176713,4420509⟩,
  ⟨4176452,4420261⟩,
  ⟨4176191,4420012⟩,
  ⟨4175930,4419764⟩,
  ⟨4175669,4419516⟩,
  ⟨4175408,4419269⟩,
  ⟨4175147,4419021⟩,
  ⟨4174887,4418773⟩,
  ⟨4174626,4418526⟩,
  ⟨4174366,4418279⟩,
  ⟨4174106,4418032⟩,
  ⟨4173846,4417785⟩,
  ⟨4173586,4417538⟩,
  ⟨4173326,4417291⟩,
  ⟨4173067,4417044⟩,
  ⟨4172807,4416798⟩,
  ⟨4172548,4416552⟩,
  ⟨4172289,4416305⟩,
  ⟨4172030,4416059⟩,
  ⟨4171771,4415813⟩
]

theorem screenA111900Block01728_01760 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01728 screenA111900Boundary01760 screenA111900Rows01728_01760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 1728 screenA111900Rows01728_01760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows01760_01792 : List CellEndpoint := [
  ⟨4171512,4415567⟩,
  ⟨4171253,4415322⟩,
  ⟨4170995,4415076⟩,
  ⟨4170736,4414831⟩,
  ⟨4170478,4414585⟩,
  ⟨4170220,4414340⟩,
  ⟨4169962,4414095⟩,
  ⟨4169704,4413850⟩,
  ⟨4169446,4413605⟩,
  ⟨4169189,4413360⟩,
  ⟨4168931,4413116⟩,
  ⟨4168674,4412871⟩,
  ⟨4168417,4412627⟩,
  ⟨4168159,4412383⟩,
  ⟨4167902,4412139⟩,
  ⟨4167646,4411895⟩,
  ⟨4167389,4411651⟩,
  ⟨4167132,4411407⟩,
  ⟨4166876,4411163⟩,
  ⟨4166620,4410920⟩,
  ⟨4166363,4410677⟩,
  ⟨4166107,4410433⟩,
  ⟨4165851,4410190⟩,
  ⟨4165596,4409947⟩,
  ⟨4165340,4409705⟩,
  ⟨4165084,4409462⟩,
  ⟨4164829,4409219⟩,
  ⟨4164574,4408977⟩,
  ⟨4164318,4408734⟩,
  ⟨4164063,4408492⟩,
  ⟨4163809,4408250⟩,
  ⟨4163554,4408008⟩
]

theorem screenA111900Block01760_01792 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01760 screenA111900Boundary01792 screenA111900Rows01760_01792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 1760 screenA111900Rows01760_01792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows01792_01824 : List CellEndpoint := [
  ⟨4163299,4407766⟩,
  ⟨4163045,4407524⟩,
  ⟨4162790,4407283⟩,
  ⟨4162536,4407041⟩,
  ⟨4162282,4406800⟩,
  ⟨4162028,4406559⟩,
  ⟨4161774,4406318⟩,
  ⟨4161520,4406077⟩,
  ⟨4161267,4405836⟩,
  ⟨4161013,4405595⟩,
  ⟨4160760,4405354⟩,
  ⟨4160506,4405114⟩,
  ⟨4160253,4404873⟩,
  ⟨4160000,4404633⟩,
  ⟨4159747,4404393⟩,
  ⟨4159495,4404153⟩,
  ⟨4159242,4403913⟩,
  ⟨4158990,4403673⟩,
  ⟨4158737,4403434⟩,
  ⟨4158485,4403194⟩,
  ⟨4158233,4402955⟩,
  ⟨4157981,4402715⟩,
  ⟨4157729,4402476⟩,
  ⟨4157477,4402237⟩,
  ⟨4157226,4401998⟩,
  ⟨4156974,4401759⟩,
  ⟨4156723,4401521⟩,
  ⟨4156472,4401282⟩,
  ⟨4156221,4401044⟩,
  ⟨4155970,4400805⟩,
  ⟨4155719,4400567⟩,
  ⟨4155468,4400329⟩
]

theorem screenA111900Block01792_01824 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01792 screenA111900Boundary01824 screenA111900Rows01792_01824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 1792 screenA111900Rows01792_01824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows01824_01856 : List CellEndpoint := [
  ⟨4155217,4400091⟩,
  ⟨4154967,4399853⟩,
  ⟨4154716,4399615⟩,
  ⟨4154466,4399378⟩,
  ⟨4154216,4399140⟩,
  ⟨4153966,4398903⟩,
  ⟨4153716,4398665⟩,
  ⟨4153466,4398428⟩,
  ⟨4153217,4398191⟩,
  ⟨4152967,4397954⟩,
  ⟨4152718,4397717⟩,
  ⟨4152469,4397481⟩,
  ⟨4152219,4397244⟩,
  ⟨4151970,4397008⟩,
  ⟨4151722,4396771⟩,
  ⟨4151473,4396535⟩,
  ⟨4151224,4396299⟩,
  ⟨4150976,4396063⟩,
  ⟨4150727,4395827⟩,
  ⟨4150479,4395591⟩,
  ⟨4150231,4395356⟩,
  ⟨4149983,4395120⟩,
  ⟨4149735,4394885⟩,
  ⟨4149487,4394649⟩,
  ⟨4149239,4394414⟩,
  ⟨4148992,4394179⟩,
  ⟨4148744,4393944⟩,
  ⟨4148497,4393709⟩,
  ⟨4148250,4393475⟩,
  ⟨4148003,4393240⟩,
  ⟨4147756,4393006⟩,
  ⟨4147509,4392771⟩
]

theorem screenA111900Block01824_01856 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01824 screenA111900Boundary01856 screenA111900Rows01824_01856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 1824 screenA111900Rows01824_01856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows01856_01888 : List CellEndpoint := [
  ⟨4147262,4392537⟩,
  ⟨4147015,4392303⟩,
  ⟨4146769,4392069⟩,
  ⟨4146523,4391835⟩,
  ⟨4146276,4391601⟩,
  ⟨4146030,4391367⟩,
  ⟨4145784,4391134⟩,
  ⟨4145538,4390900⟩,
  ⟨4145292,4390667⟩,
  ⟨4145047,4390434⟩,
  ⟨4144801,4390201⟩,
  ⟨4144556,4389968⟩,
  ⟨4144311,4389735⟩,
  ⟨4144065,4389502⟩,
  ⟨4143820,4389269⟩,
  ⟨4143575,4389037⟩,
  ⟨4143330,4388804⟩,
  ⟨4143086,4388572⟩,
  ⟨4142841,4388340⟩,
  ⟨4142597,4388108⟩,
  ⟨4142352,4387876⟩,
  ⟨4142108,4387644⟩,
  ⟨4141864,4387412⟩,
  ⟨4141620,4387180⟩,
  ⟨4141376,4386949⟩,
  ⟨4141132,4386718⟩,
  ⟨4140889,4386486⟩,
  ⟨4140645,4386255⟩,
  ⟨4140402,4386024⟩,
  ⟨4140158,4385793⟩,
  ⟨4139915,4385562⟩,
  ⟨4139672,4385331⟩
]

theorem screenA111900Block01856_01888 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01856 screenA111900Boundary01888 screenA111900Rows01856_01888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 1856 screenA111900Rows01856_01888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows01888_01920 : List CellEndpoint := [
  ⟨4139429,4385101⟩,
  ⟨4139186,4384870⟩,
  ⟨4138943,4384640⟩,
  ⟨4138701,4384409⟩,
  ⟨4138458,4384179⟩,
  ⟨4138216,4383949⟩,
  ⟨4137974,4383719⟩,
  ⟨4137732,4383489⟩,
  ⟨4137490,4383259⟩,
  ⟨4137248,4383030⟩,
  ⟨4137006,4382800⟩,
  ⟨4136764,4382571⟩,
  ⟨4136522,4382342⟩,
  ⟨4136281,4382112⟩,
  ⟨4136040,4381883⟩,
  ⟨4135798,4381654⟩,
  ⟨4135557,4381425⟩,
  ⟨4135316,4381197⟩,
  ⟨4135075,4380968⟩,
  ⟨4134835,4380739⟩,
  ⟨4134594,4380511⟩,
  ⟨4134353,4380283⟩,
  ⟨4134113,4380054⟩,
  ⟨4133873,4379826⟩,
  ⟨4133632,4379598⟩,
  ⟨4133392,4379370⟩,
  ⟨4133152,4379143⟩,
  ⟨4132912,4378915⟩,
  ⟨4132673,4378687⟩,
  ⟨4132433,4378460⟩,
  ⟨4132193,4378232⟩,
  ⟨4131954,4378005⟩
]

theorem screenA111900Block01888_01920 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01888 screenA111900Boundary01920 screenA111900Rows01888_01920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 1888 screenA111900Rows01888_01920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows01920_01952 : List CellEndpoint := [
  ⟨4131715,4377778⟩,
  ⟨4131475,4377551⟩,
  ⟨4131236,4377324⟩,
  ⟨4130997,4377097⟩,
  ⟨4130758,4376871⟩,
  ⟨4130520,4376644⟩,
  ⟨4130281,4376417⟩,
  ⟨4130042,4376191⟩,
  ⟨4129804,4375965⟩,
  ⟨4129566,4375739⟩,
  ⟨4129328,4375512⟩,
  ⟨4129089,4375286⟩,
  ⟨4128851,4375061⟩,
  ⟨4128614,4374835⟩,
  ⟨4128376,4374609⟩,
  ⟨4128138,4374384⟩,
  ⟨4127901,4374158⟩,
  ⟨4127663,4373933⟩,
  ⟨4127426,4373708⟩,
  ⟨4127189,4373483⟩,
  ⟨4126952,4373258⟩,
  ⟨4126715,4373033⟩,
  ⟨4126478,4372808⟩,
  ⟨4126241,4372583⟩,
  ⟨4126004,4372358⟩,
  ⟨4125768,4372134⟩,
  ⟨4125531,4371910⟩,
  ⟨4125295,4371685⟩,
  ⟨4125059,4371461⟩,
  ⟨4124823,4371237⟩,
  ⟨4124587,4371013⟩,
  ⟨4124351,4370789⟩
]

theorem screenA111900Block01920_01952 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01920 screenA111900Boundary01952 screenA111900Rows01920_01952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 1920 screenA111900Rows01920_01952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows01952_01984 : List CellEndpoint := [
  ⟨4124115,4370565⟩,
  ⟨4123879,4370342⟩,
  ⟨4123644,4370118⟩,
  ⟨4123408,4369895⟩,
  ⟨4123173,4369671⟩,
  ⟨4122937,4369448⟩,
  ⟨4122702,4369225⟩,
  ⟨4122467,4369002⟩,
  ⟨4122232,4368779⟩,
  ⟨4121998,4368556⟩,
  ⟨4121763,4368334⟩,
  ⟨4121528,4368111⟩,
  ⟨4121294,4367888⟩,
  ⟨4121059,4367666⟩,
  ⟨4120825,4367444⟩,
  ⟨4120591,4367222⟩,
  ⟨4120357,4366999⟩,
  ⟨4120123,4366777⟩,
  ⟨4119889,4366555⟩,
  ⟨4119655,4366334⟩,
  ⟨4119422,4366112⟩,
  ⟨4119188,4365890⟩,
  ⟨4118955,4365669⟩,
  ⟨4118721,4365448⟩,
  ⟨4118488,4365226⟩,
  ⟨4118255,4365005⟩,
  ⟨4118022,4364784⟩,
  ⟨4117789,4364563⟩,
  ⟨4117556,4364342⟩,
  ⟨4117324,4364121⟩,
  ⟨4117091,4363901⟩,
  ⟨4116859,4363680⟩
]

theorem screenA111900Block01952_01984 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01952 screenA111900Boundary01984 screenA111900Rows01952_01984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 1952 screenA111900Rows01952_01984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows01984_02016 : List CellEndpoint := [
  ⟨4116626,4363460⟩,
  ⟨4116394,4363239⟩,
  ⟨4116162,4363019⟩,
  ⟨4115930,4362799⟩,
  ⟨4115698,4362579⟩,
  ⟨4115466,4362359⟩,
  ⟨4115234,4362139⟩,
  ⟨4115002,4361919⟩,
  ⟨4114771,4361699⟩,
  ⟨4114540,4361480⟩,
  ⟨4114308,4361260⟩,
  ⟨4114077,4361041⟩,
  ⟨4113846,4360822⟩,
  ⟨4113615,4360602⟩,
  ⟨4113384,4360383⟩,
  ⟨4113153,4360164⟩,
  ⟨4112922,4359946⟩,
  ⟨4112692,4359727⟩,
  ⟨4112461,4359508⟩,
  ⟨4112231,4359290⟩,
  ⟨4112001,4359071⟩,
  ⟨4111770,4358853⟩,
  ⟨4111540,4358634⟩,
  ⟨4111310,4358416⟩,
  ⟨4111080,4358198⟩,
  ⟨4110851,4357980⟩,
  ⟨4110621,4357762⟩,
  ⟨4110391,4357544⟩,
  ⟨4110162,4357327⟩,
  ⟨4109933,4357109⟩,
  ⟨4109703,4356892⟩,
  ⟨4109474,4356674⟩
]

theorem screenA111900Block01984_02016 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01984 screenA111900Boundary02016 screenA111900Rows01984_02016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 1984 screenA111900Rows01984_02016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows02016_02048 : List CellEndpoint := [
  ⟨4109245,4356457⟩,
  ⟨4109016,4356240⟩,
  ⟨4108787,4356023⟩,
  ⟨4108559,4355806⟩,
  ⟨4108330,4355589⟩,
  ⟨4108101,4355372⟩,
  ⟨4107873,4355155⟩,
  ⟨4107645,4354939⟩,
  ⟨4107416,4354722⟩,
  ⟨4107188,4354506⟩,
  ⟨4106960,4354289⟩,
  ⟨4106732,4354073⟩,
  ⟨4106504,4353857⟩,
  ⟨4106277,4353641⟩,
  ⟨4106049,4353425⟩,
  ⟨4105821,4353209⟩,
  ⟨4105594,4352993⟩,
  ⟨4105367,4352778⟩,
  ⟨4105139,4352562⟩,
  ⟨4104912,4352347⟩,
  ⟨4104685,4352131⟩,
  ⟨4104458,4351916⟩,
  ⟨4104231,4351701⟩,
  ⟨4104005,4351486⟩,
  ⟨4103778,4351271⟩,
  ⟨4103552,4351056⟩,
  ⟨4103325,4350841⟩,
  ⟨4103099,4350627⟩,
  ⟨4102873,4350412⟩,
  ⟨4102646,4350198⟩,
  ⟨4102420,4349983⟩,
  ⟨4102194,4349769⟩
]

theorem screenA111900Block02016_02048 : GridCertificateBlock screenA111900Parameters screenA111900Boundary02016 screenA111900Boundary02048 screenA111900Rows02016_02048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 2016 screenA111900Rows02016_02048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows01536_01600 : List CellEndpoint := screenA111900Rows01536_01568++screenA111900Rows01568_01600
theorem screenA111900Block01536_01600 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01536 screenA111900Boundary01600 screenA111900Rows01536_01600 :=
  screenA111900Block01536_01568.append screenA111900Block01568_01600

def screenA111900Rows01600_01664 : List CellEndpoint := screenA111900Rows01600_01632++screenA111900Rows01632_01664
theorem screenA111900Block01600_01664 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01600 screenA111900Boundary01664 screenA111900Rows01600_01664 :=
  screenA111900Block01600_01632.append screenA111900Block01632_01664

def screenA111900Rows01536_01664 : List CellEndpoint := screenA111900Rows01536_01600++screenA111900Rows01600_01664
theorem screenA111900Block01536_01664 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01536 screenA111900Boundary01664 screenA111900Rows01536_01664 :=
  screenA111900Block01536_01600.append screenA111900Block01600_01664

def screenA111900Rows01664_01728 : List CellEndpoint := screenA111900Rows01664_01696++screenA111900Rows01696_01728
theorem screenA111900Block01664_01728 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01664 screenA111900Boundary01728 screenA111900Rows01664_01728 :=
  screenA111900Block01664_01696.append screenA111900Block01696_01728

def screenA111900Rows01728_01792 : List CellEndpoint := screenA111900Rows01728_01760++screenA111900Rows01760_01792
theorem screenA111900Block01728_01792 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01728 screenA111900Boundary01792 screenA111900Rows01728_01792 :=
  screenA111900Block01728_01760.append screenA111900Block01760_01792

def screenA111900Rows01664_01792 : List CellEndpoint := screenA111900Rows01664_01728++screenA111900Rows01728_01792
theorem screenA111900Block01664_01792 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01664 screenA111900Boundary01792 screenA111900Rows01664_01792 :=
  screenA111900Block01664_01728.append screenA111900Block01728_01792

def screenA111900Rows01536_01792 : List CellEndpoint := screenA111900Rows01536_01664++screenA111900Rows01664_01792
theorem screenA111900Block01536_01792 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01536 screenA111900Boundary01792 screenA111900Rows01536_01792 :=
  screenA111900Block01536_01664.append screenA111900Block01664_01792

def screenA111900Rows01792_01856 : List CellEndpoint := screenA111900Rows01792_01824++screenA111900Rows01824_01856
theorem screenA111900Block01792_01856 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01792 screenA111900Boundary01856 screenA111900Rows01792_01856 :=
  screenA111900Block01792_01824.append screenA111900Block01824_01856

def screenA111900Rows01856_01920 : List CellEndpoint := screenA111900Rows01856_01888++screenA111900Rows01888_01920
theorem screenA111900Block01856_01920 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01856 screenA111900Boundary01920 screenA111900Rows01856_01920 :=
  screenA111900Block01856_01888.append screenA111900Block01888_01920

def screenA111900Rows01792_01920 : List CellEndpoint := screenA111900Rows01792_01856++screenA111900Rows01856_01920
theorem screenA111900Block01792_01920 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01792 screenA111900Boundary01920 screenA111900Rows01792_01920 :=
  screenA111900Block01792_01856.append screenA111900Block01856_01920

def screenA111900Rows01920_01984 : List CellEndpoint := screenA111900Rows01920_01952++screenA111900Rows01952_01984
theorem screenA111900Block01920_01984 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01920 screenA111900Boundary01984 screenA111900Rows01920_01984 :=
  screenA111900Block01920_01952.append screenA111900Block01952_01984

def screenA111900Rows01984_02048 : List CellEndpoint := screenA111900Rows01984_02016++screenA111900Rows02016_02048
theorem screenA111900Block01984_02048 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01984 screenA111900Boundary02048 screenA111900Rows01984_02048 :=
  screenA111900Block01984_02016.append screenA111900Block02016_02048

def screenA111900Rows01920_02048 : List CellEndpoint := screenA111900Rows01920_01984++screenA111900Rows01984_02048
theorem screenA111900Block01920_02048 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01920 screenA111900Boundary02048 screenA111900Rows01920_02048 :=
  screenA111900Block01920_01984.append screenA111900Block01984_02048

def screenA111900Rows01792_02048 : List CellEndpoint := screenA111900Rows01792_01920++screenA111900Rows01920_02048
theorem screenA111900Block01792_02048 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01792 screenA111900Boundary02048 screenA111900Rows01792_02048 :=
  screenA111900Block01792_01920.append screenA111900Block01920_02048

def screenA111900Rows01536_02048 : List CellEndpoint := screenA111900Rows01536_01792++screenA111900Rows01792_02048
theorem screenA111900Block01536_02048 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01536 screenA111900Boundary02048 screenA111900Rows01536_02048 :=
  screenA111900Block01536_01792.append screenA111900Block01792_02048

end V8.RealModel.ScreenGrid
