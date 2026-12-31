import V8Math.ScreenA230300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA230300Rows02560_02592 : List CellEndpoint := [
  ⟨4174680,4418499⟩,
  ⟨4174502,4418330⟩,
  ⟨4174325,4418161⟩,
  ⟨4174147,4417992⟩,
  ⟨4173969,4417824⟩,
  ⟨4173792,4417655⟩,
  ⟨4173614,4417486⟩,
  ⟨4173437,4417318⟩,
  ⟨4173260,4417149⟩,
  ⟨4173082,4416981⟩,
  ⟨4172905,4416813⟩,
  ⟨4172728,4416645⟩,
  ⟨4172551,4416476⟩,
  ⟨4172374,4416308⟩,
  ⟨4172197,4416140⟩,
  ⟨4172020,4415972⟩,
  ⟨4171843,4415804⟩,
  ⟨4171667,4415636⟩,
  ⟨4171490,4415468⟩,
  ⟨4171313,4415301⟩,
  ⟨4171137,4415133⟩,
  ⟨4170960,4414965⟩,
  ⟨4170784,4414798⟩,
  ⟨4170607,4414630⟩,
  ⟨4170431,4414463⟩,
  ⟨4170255,4414295⟩,
  ⟨4170078,4414128⟩,
  ⟨4169902,4413961⟩,
  ⟨4169726,4413793⟩,
  ⟨4169550,4413626⟩,
  ⟨4169374,4413459⟩,
  ⟨4169198,4413292⟩
]

theorem screenA230300Block02560_02592 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02560 screenA230300Boundary02592 screenA230300Rows02560_02592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 2560 screenA230300Rows02560_02592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows02592_02624 : List CellEndpoint := [
  ⟨4169022,4413125⟩,
  ⟨4168847,4412958⟩,
  ⟨4168671,4412791⟩,
  ⟨4168495,4412624⟩,
  ⟨4168320,4412457⟩,
  ⟨4168144,4412291⟩,
  ⟨4167969,4412124⟩,
  ⟨4167793,4411957⟩,
  ⟨4167618,4411791⟩,
  ⟨4167443,4411624⟩,
  ⟨4167267,4411458⟩,
  ⟨4167092,4411292⟩,
  ⟨4166917,4411125⟩,
  ⟨4166742,4410959⟩,
  ⟨4166567,4410793⟩,
  ⟨4166392,4410627⟩,
  ⟨4166217,4410461⟩,
  ⟨4166042,4410295⟩,
  ⟨4165868,4410129⟩,
  ⟨4165693,4409963⟩,
  ⟨4165518,4409797⟩,
  ⟨4165344,4409631⟩,
  ⟨4165169,4409465⟩,
  ⟨4164995,4409300⟩,
  ⟨4164820,4409134⟩,
  ⟨4164646,4408969⟩,
  ⟨4164472,4408803⟩,
  ⟨4164297,4408638⟩,
  ⟨4164123,4408472⟩,
  ⟨4163949,4408307⟩,
  ⟨4163775,4408142⟩,
  ⟨4163601,4407976⟩
]

theorem screenA230300Block02592_02624 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02592 screenA230300Boundary02624 screenA230300Rows02592_02624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 2592 screenA230300Rows02592_02624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows02624_02656 : List CellEndpoint := [
  ⟨4163427,4407811⟩,
  ⟨4163253,4407646⟩,
  ⟨4163080,4407481⟩,
  ⟨4162906,4407316⟩,
  ⟨4162732,4407151⟩,
  ⟨4162559,4406986⟩,
  ⟨4162385,4406822⟩,
  ⟨4162212,4406657⟩,
  ⟨4162038,4406492⟩,
  ⟨4161865,4406327⟩,
  ⟨4161691,4406163⟩,
  ⟨4161518,4405998⟩,
  ⟨4161345,4405834⟩,
  ⟨4161172,4405669⟩,
  ⟨4160999,4405505⟩,
  ⟨4160826,4405341⟩,
  ⟨4160653,4405176⟩,
  ⟨4160480,4405012⟩,
  ⟨4160307,4404848⟩,
  ⟨4160134,4404684⟩,
  ⟨4159961,4404520⟩,
  ⟨4159789,4404356⟩,
  ⟨4159616,4404192⟩,
  ⟨4159444,4404028⟩,
  ⟨4159271,4403865⟩,
  ⟨4159099,4403701⟩,
  ⟨4158926,4403537⟩,
  ⟨4158754,4403374⟩,
  ⟨4158582,4403210⟩,
  ⟨4158409,4403046⟩,
  ⟨4158237,4402883⟩,
  ⟨4158065,4402720⟩
]

theorem screenA230300Block02624_02656 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02624 screenA230300Boundary02656 screenA230300Rows02624_02656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 2624 screenA230300Rows02624_02656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows02656_02688 : List CellEndpoint := [
  ⟨4157893,4402556⟩,
  ⟨4157721,4402393⟩,
  ⟨4157549,4402230⟩,
  ⟨4157378,4402067⟩,
  ⟨4157206,4401903⟩,
  ⟨4157034,4401740⟩,
  ⟨4156862,4401577⟩,
  ⟨4156691,4401414⟩,
  ⟨4156519,4401251⟩,
  ⟨4156348,4401089⟩,
  ⟨4156176,4400926⟩,
  ⟨4156005,4400763⟩,
  ⟨4155833,4400600⟩,
  ⟨4155662,4400438⟩,
  ⟨4155491,4400275⟩,
  ⟨4155320,4400113⟩,
  ⟨4155149,4399950⟩,
  ⟨4154978,4399788⟩,
  ⟨4154807,4399626⟩,
  ⟨4154636,4399463⟩,
  ⟨4154465,4399301⟩,
  ⟨4154294,4399139⟩,
  ⟨4154123,4398977⟩,
  ⟨4153953,4398815⟩,
  ⟨4153782,4398653⟩,
  ⟨4153611,4398491⟩,
  ⟨4153441,4398329⟩,
  ⟨4153270,4398167⟩,
  ⟨4153100,4398005⟩,
  ⟨4152930,4397843⟩,
  ⟨4152759,4397682⟩,
  ⟨4152589,4397520⟩
]

theorem screenA230300Block02656_02688 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02656 screenA230300Boundary02688 screenA230300Rows02656_02688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 2656 screenA230300Rows02656_02688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows02688_02720 : List CellEndpoint := [
  ⟨4152419,4397358⟩,
  ⟨4152249,4397197⟩,
  ⟨4152079,4397035⟩,
  ⟨4151909,4396874⟩,
  ⟨4151739,4396713⟩,
  ⟨4151569,4396551⟩,
  ⟨4151399,4396390⟩,
  ⟨4151229,4396229⟩,
  ⟨4151059,4396068⟩,
  ⟨4150890,4395907⟩,
  ⟨4150720,4395746⟩,
  ⟨4150551,4395585⟩,
  ⟨4150381,4395424⟩,
  ⟨4150212,4395263⟩,
  ⟨4150042,4395102⟩,
  ⟨4149873,4394941⟩,
  ⟨4149704,4394781⟩,
  ⟨4149534,4394620⟩,
  ⟨4149365,4394459⟩,
  ⟨4149196,4394299⟩,
  ⟨4149027,4394138⟩,
  ⟨4148858,4393978⟩,
  ⟨4148689,4393818⟩,
  ⟨4148520,4393657⟩,
  ⟨4148351,4393497⟩,
  ⟨4148183,4393337⟩,
  ⟨4148014,4393177⟩,
  ⟨4147845,4393016⟩,
  ⟨4147677,4392856⟩,
  ⟨4147508,4392696⟩,
  ⟨4147340,4392536⟩,
  ⟨4147171,4392377⟩
]

theorem screenA230300Block02688_02720 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02688 screenA230300Boundary02720 screenA230300Rows02688_02720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 2688 screenA230300Rows02688_02720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows02720_02752 : List CellEndpoint := [
  ⟨4147003,4392217⟩,
  ⟨4146834,4392057⟩,
  ⟨4146666,4391897⟩,
  ⟨4146498,4391738⟩,
  ⟨4146330,4391578⟩,
  ⟨4146162,4391418⟩,
  ⟨4145994,4391259⟩,
  ⟨4145826,4391099⟩,
  ⟨4145658,4390940⟩,
  ⟨4145490,4390781⟩,
  ⟨4145322,4390621⟩,
  ⟨4145154,4390462⟩,
  ⟨4144987,4390303⟩,
  ⟨4144819,4390144⟩,
  ⟨4144651,4389984⟩,
  ⟨4144484,4389825⟩,
  ⟨4144316,4389666⟩,
  ⟨4144149,4389507⟩,
  ⟨4143981,4389349⟩,
  ⟨4143814,4389190⟩,
  ⟨4143647,4389031⟩,
  ⟨4143480,4388872⟩,
  ⟨4143312,4388714⟩,
  ⟨4143145,4388555⟩,
  ⟨4142978,4388396⟩,
  ⟨4142811,4388238⟩,
  ⟨4142644,4388079⟩,
  ⟨4142477,4387921⟩,
  ⟨4142311,4387763⟩,
  ⟨4142144,4387604⟩,
  ⟨4141977,4387446⟩,
  ⟨4141810,4387288⟩
]

theorem screenA230300Block02720_02752 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02720 screenA230300Boundary02752 screenA230300Rows02720_02752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 2720 screenA230300Rows02720_02752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows02752_02784 : List CellEndpoint := [
  ⟨4141644,4387130⟩,
  ⟨4141477,4386972⟩,
  ⟨4141311,4386814⟩,
  ⟨4141144,4386656⟩,
  ⟨4140978,4386498⟩,
  ⟨4140811,4386340⟩,
  ⟨4140645,4386182⟩,
  ⟨4140479,4386024⟩,
  ⟨4140313,4385866⟩,
  ⟨4140147,4385709⟩,
  ⟨4139981,4385551⟩,
  ⟨4139815,4385393⟩,
  ⟨4139649,4385236⟩,
  ⟨4139483,4385078⟩,
  ⟨4139317,4384921⟩,
  ⟨4139151,4384764⟩,
  ⟨4138985,4384606⟩,
  ⟨4138820,4384449⟩,
  ⟨4138654,4384292⟩,
  ⟨4138488,4384135⟩,
  ⟨4138323,4383978⟩,
  ⟨4138157,4383820⟩,
  ⟨4137992,4383663⟩,
  ⟨4137826,4383506⟩,
  ⟨4137661,4383350⟩,
  ⟨4137496,4383193⟩,
  ⟨4137331,4383036⟩,
  ⟨4137165,4382879⟩,
  ⟨4137000,4382722⟩,
  ⟨4136835,4382566⟩,
  ⟨4136670,4382409⟩,
  ⟨4136505,4382253⟩
]

theorem screenA230300Block02752_02784 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02752 screenA230300Boundary02784 screenA230300Rows02752_02784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 2752 screenA230300Rows02752_02784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows02784_02816 : List CellEndpoint := [
  ⟨4136340,4382096⟩,
  ⟨4136176,4381940⟩,
  ⟨4136011,4381783⟩,
  ⟨4135846,4381627⟩,
  ⟨4135681,4381471⟩,
  ⟨4135517,4381314⟩,
  ⟨4135352,4381158⟩,
  ⟨4135188,4381002⟩,
  ⟨4135023,4380846⟩,
  ⟨4134859,4380690⟩,
  ⟨4134694,4380534⟩,
  ⟨4134530,4380378⟩,
  ⟨4134366,4380222⟩,
  ⟨4134202,4380066⟩,
  ⟨4134037,4379910⟩,
  ⟨4133873,4379755⟩,
  ⟨4133709,4379599⟩,
  ⟨4133545,4379443⟩,
  ⟨4133381,4379288⟩,
  ⟨4133217,4379132⟩,
  ⟨4133054,4378977⟩,
  ⟨4132890,4378821⟩,
  ⟨4132726,4378666⟩,
  ⟨4132562,4378511⟩,
  ⟨4132399,4378355⟩,
  ⟨4132235,4378200⟩,
  ⟨4132072,4378045⟩,
  ⟨4131908,4377890⟩,
  ⟨4131745,4377735⟩,
  ⟨4131581,4377580⟩,
  ⟨4131418,4377425⟩,
  ⟨4131255,4377270⟩
]

theorem screenA230300Block02784_02816 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02784 screenA230300Boundary02816 screenA230300Rows02784_02816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 2784 screenA230300Rows02784_02816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows02816_02848 : List CellEndpoint := [
  ⟨4131092,4377115⟩,
  ⟨4130928,4376960⟩,
  ⟨4130765,4376805⟩,
  ⟨4130602,4376651⟩,
  ⟨4130439,4376496⟩,
  ⟨4130276,4376341⟩,
  ⟨4130113,4376187⟩,
  ⟨4129951,4376032⟩,
  ⟨4129788,4375878⟩,
  ⟨4129625,4375723⟩,
  ⟨4129462,4375569⟩,
  ⟨4129300,4375414⟩,
  ⟨4129137,4375260⟩,
  ⟨4128975,4375106⟩,
  ⟨4128812,4374952⟩,
  ⟨4128650,4374798⟩,
  ⟨4128487,4374644⟩,
  ⟨4128325,4374489⟩,
  ⟨4128163,4374335⟩,
  ⟨4128000,4374182⟩,
  ⟨4127838,4374028⟩,
  ⟨4127676,4373874⟩,
  ⟨4127514,4373720⟩,
  ⟨4127352,4373566⟩,
  ⟨4127190,4373413⟩,
  ⟨4127028,4373259⟩,
  ⟨4126866,4373105⟩,
  ⟨4126705,4372952⟩,
  ⟨4126543,4372798⟩,
  ⟨4126381,4372645⟩,
  ⟨4126219,4372491⟩,
  ⟨4126058,4372338⟩
]

theorem screenA230300Block02816_02848 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02816 screenA230300Boundary02848 screenA230300Rows02816_02848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 2816 screenA230300Rows02816_02848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows02848_02880 : List CellEndpoint := [
  ⟨4125896,4372185⟩,
  ⟨4125735,4372032⟩,
  ⟨4125573,4371878⟩,
  ⟨4125412,4371725⟩,
  ⟨4125250,4371572⟩,
  ⟨4125089,4371419⟩,
  ⟨4124928,4371266⟩,
  ⟨4124767,4371113⟩,
  ⟨4124606,4370960⟩,
  ⟨4124444,4370807⟩,
  ⟨4124283,4370655⟩,
  ⟨4124122,4370502⟩,
  ⟨4123961,4370349⟩,
  ⟨4123801,4370196⟩,
  ⟨4123640,4370044⟩,
  ⟨4123479,4369891⟩,
  ⟨4123318,4369739⟩,
  ⟨4123157,4369586⟩,
  ⟨4122997,4369434⟩,
  ⟨4122836,4369281⟩,
  ⟨4122676,4369129⟩,
  ⟨4122515,4368977⟩,
  ⟨4122355,4368825⟩,
  ⟨4122194,4368672⟩,
  ⟨4122034,4368520⟩,
  ⟨4121874,4368368⟩,
  ⟨4121713,4368216⟩,
  ⟨4121553,4368064⟩,
  ⟨4121393,4367912⟩,
  ⟨4121233,4367760⟩,
  ⟨4121073,4367608⟩,
  ⟨4120913,4367457⟩
]

theorem screenA230300Block02848_02880 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02848 screenA230300Boundary02880 screenA230300Rows02848_02880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 2848 screenA230300Rows02848_02880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows02880_02912 : List CellEndpoint := [
  ⟨4120753,4367305⟩,
  ⟨4120593,4367153⟩,
  ⟨4120433,4367001⟩,
  ⟨4120273,4366850⟩,
  ⟨4120114,4366698⟩,
  ⟨4119954,4366547⟩,
  ⟨4119794,4366395⟩,
  ⟨4119635,4366244⟩,
  ⟨4119475,4366093⟩,
  ⟨4119316,4365941⟩,
  ⟨4119156,4365790⟩,
  ⟨4118997,4365639⟩,
  ⟨4118837,4365488⟩,
  ⟨4118678,4365336⟩,
  ⟨4118519,4365185⟩,
  ⟨4118360,4365034⟩,
  ⟨4118201,4364883⟩,
  ⟨4118041,4364732⟩,
  ⟨4117882,4364581⟩,
  ⟨4117723,4364431⟩,
  ⟨4117564,4364280⟩,
  ⟨4117405,4364129⟩,
  ⟨4117247,4363978⟩,
  ⟨4117088,4363828⟩,
  ⟨4116929,4363677⟩,
  ⟨4116770,4363527⟩,
  ⟨4116612,4363376⟩,
  ⟨4116453,4363226⟩,
  ⟨4116294,4363075⟩,
  ⟨4116136,4362925⟩,
  ⟨4115978,4362774⟩,
  ⟨4115819,4362624⟩
]

theorem screenA230300Block02880_02912 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02880 screenA230300Boundary02912 screenA230300Rows02880_02912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 2880 screenA230300Rows02880_02912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows02912_02944 : List CellEndpoint := [
  ⟨4115661,4362474⟩,
  ⟨4115502,4362324⟩,
  ⟨4115344,4362174⟩,
  ⟨4115186,4362023⟩,
  ⟨4115028,4361873⟩,
  ⟨4114870,4361723⟩,
  ⟨4114712,4361573⟩,
  ⟨4114554,4361424⟩,
  ⟨4114396,4361274⟩,
  ⟨4114238,4361124⟩,
  ⟨4114080,4360974⟩,
  ⟨4113922,4360824⟩,
  ⟨4113764,4360675⟩,
  ⟨4113606,4360525⟩,
  ⟨4113449,4360375⟩,
  ⟨4113291,4360226⟩,
  ⟨4113133,4360076⟩,
  ⟨4112976,4359927⟩,
  ⟨4112818,4359778⟩,
  ⟨4112661,4359628⟩,
  ⟨4112504,4359479⟩,
  ⟨4112346,4359330⟩,
  ⟨4112189,4359180⟩,
  ⟨4112032,4359031⟩,
  ⟨4111874,4358882⟩,
  ⟨4111717,4358733⟩,
  ⟨4111560,4358584⟩,
  ⟨4111403,4358435⟩,
  ⟨4111246,4358286⟩,
  ⟨4111089,4358137⟩,
  ⟨4110932,4357988⟩,
  ⟨4110775,4357840⟩
]

theorem screenA230300Block02912_02944 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02912 screenA230300Boundary02944 screenA230300Rows02912_02944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 2912 screenA230300Rows02912_02944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows02944_02976 : List CellEndpoint := [
  ⟨4110619,4357691⟩,
  ⟨4110462,4357542⟩,
  ⟨4110305,4357394⟩,
  ⟨4110148,4357245⟩,
  ⟨4109992,4357096⟩,
  ⟨4109835,4356948⟩,
  ⟨4109679,4356799⟩,
  ⟨4109522,4356651⟩,
  ⟨4109366,4356503⟩,
  ⟨4109209,4356354⟩,
  ⟨4109053,4356206⟩,
  ⟨4108897,4356058⟩,
  ⟨4108740,4355909⟩,
  ⟨4108584,4355761⟩,
  ⟨4108428,4355613⟩,
  ⟨4108272,4355465⟩,
  ⟨4108116,4355317⟩,
  ⟨4107960,4355169⟩,
  ⟨4107804,4355021⟩,
  ⟨4107648,4354873⟩,
  ⟨4107492,4354725⟩,
  ⟨4107336,4354578⟩,
  ⟨4107180,4354430⟩,
  ⟨4107025,4354282⟩,
  ⟨4106869,4354135⟩,
  ⟨4106713,4353987⟩,
  ⟨4106558,4353839⟩,
  ⟨4106402,4353692⟩,
  ⟨4106247,4353544⟩,
  ⟨4106091,4353397⟩,
  ⟨4105936,4353250⟩,
  ⟨4105781,4353102⟩
]

theorem screenA230300Block02944_02976 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02944 screenA230300Boundary02976 screenA230300Rows02944_02976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 2944 screenA230300Rows02944_02976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows02976_03008 : List CellEndpoint := [
  ⟨4105625,4352955⟩,
  ⟨4105470,4352808⟩,
  ⟨4105315,4352660⟩,
  ⟨4105160,4352513⟩,
  ⟨4105005,4352366⟩,
  ⟨4104849,4352219⟩,
  ⟨4104694,4352072⟩,
  ⟨4104539,4351925⟩,
  ⟨4104385,4351778⟩,
  ⟨4104230,4351631⟩,
  ⟨4104075,4351484⟩,
  ⟨4103920,4351338⟩,
  ⟨4103765,4351191⟩,
  ⟨4103611,4351044⟩,
  ⟨4103456,4350897⟩,
  ⟨4103301,4350751⟩,
  ⟨4103147,4350604⟩,
  ⟨4102992,4350458⟩,
  ⟨4102838,4350311⟩,
  ⟨4102683,4350165⟩,
  ⟨4102529,4350018⟩,
  ⟨4102375,4349872⟩,
  ⟨4102220,4349726⟩,
  ⟨4102066,4349579⟩,
  ⟨4101912,4349433⟩,
  ⟨4101758,4349287⟩,
  ⟨4101604,4349141⟩,
  ⟨4101450,4348995⟩,
  ⟨4101296,4348849⟩,
  ⟨4101142,4348703⟩,
  ⟨4100988,4348557⟩,
  ⟨4100834,4348411⟩
]

theorem screenA230300Block02976_03008 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02976 screenA230300Boundary03008 screenA230300Rows02976_03008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 2976 screenA230300Rows02976_03008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows03008_03040 : List CellEndpoint := [
  ⟨4100680,4348265⟩,
  ⟨4100526,4348119⟩,
  ⟨4100373,4347973⟩,
  ⟨4100219,4347827⟩,
  ⟨4100065,4347682⟩,
  ⟨4099912,4347536⟩,
  ⟨4099758,4347391⟩,
  ⟨4099605,4347245⟩,
  ⟨4099451,4347099⟩,
  ⟨4099298,4346954⟩,
  ⟨4099144,4346809⟩,
  ⟨4098991,4346663⟩,
  ⟨4098838,4346518⟩,
  ⟨4098685,4346372⟩,
  ⟨4098531,4346227⟩,
  ⟨4098378,4346082⟩,
  ⟨4098225,4345937⟩,
  ⟨4098072,4345792⟩,
  ⟨4097919,4345647⟩,
  ⟨4097766,4345502⟩,
  ⟨4097613,4345357⟩,
  ⟨4097460,4345212⟩,
  ⟨4097308,4345067⟩,
  ⟨4097155,4344922⟩,
  ⟨4097002,4344777⟩,
  ⟨4096849,4344632⟩,
  ⟨4096697,4344487⟩,
  ⟨4096544,4344343⟩,
  ⟨4096392,4344198⟩,
  ⟨4096239,4344053⟩,
  ⟨4096087,4343909⟩,
  ⟨4095934,4343764⟩
]

theorem screenA230300Block03008_03040 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03008 screenA230300Boundary03040 screenA230300Rows03008_03040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 3008 screenA230300Rows03008_03040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows03040_03072 : List CellEndpoint := [
  ⟨4095782,4343620⟩,
  ⟨4095629,4343475⟩,
  ⟨4095477,4343331⟩,
  ⟨4095325,4343187⟩,
  ⟨4095173,4343042⟩,
  ⟨4095021,4342898⟩,
  ⟨4094869,4342754⟩,
  ⟨4094716,4342610⟩,
  ⟨4094564,4342466⟩,
  ⟨4094412,4342322⟩,
  ⟨4094261,4342177⟩,
  ⟨4094109,4342033⟩,
  ⟨4093957,4341890⟩,
  ⟨4093805,4341746⟩,
  ⟨4093653,4341602⟩,
  ⟨4093502,4341458⟩,
  ⟨4093350,4341314⟩,
  ⟨4093198,4341170⟩,
  ⟨4093047,4341027⟩,
  ⟨4092895,4340883⟩,
  ⟨4092744,4340739⟩,
  ⟨4092592,4340596⟩,
  ⟨4092441,4340452⟩,
  ⟨4092290,4340309⟩,
  ⟨4092138,4340165⟩,
  ⟨4091987,4340022⟩,
  ⟨4091836,4339878⟩,
  ⟨4091685,4339735⟩,
  ⟨4091534,4339592⟩,
  ⟨4091383,4339449⟩,
  ⟨4091232,4339305⟩,
  ⟨4091081,4339162⟩
]

theorem screenA230300Block03040_03072 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03040 screenA230300Boundary03072 screenA230300Rows03040_03072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 3040 screenA230300Rows03040_03072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows02560_02624 : List CellEndpoint := screenA230300Rows02560_02592++screenA230300Rows02592_02624
theorem screenA230300Block02560_02624 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02560 screenA230300Boundary02624 screenA230300Rows02560_02624 :=
  screenA230300Block02560_02592.append screenA230300Block02592_02624

def screenA230300Rows02624_02688 : List CellEndpoint := screenA230300Rows02624_02656++screenA230300Rows02656_02688
theorem screenA230300Block02624_02688 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02624 screenA230300Boundary02688 screenA230300Rows02624_02688 :=
  screenA230300Block02624_02656.append screenA230300Block02656_02688

def screenA230300Rows02560_02688 : List CellEndpoint := screenA230300Rows02560_02624++screenA230300Rows02624_02688
theorem screenA230300Block02560_02688 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02560 screenA230300Boundary02688 screenA230300Rows02560_02688 :=
  screenA230300Block02560_02624.append screenA230300Block02624_02688

def screenA230300Rows02688_02752 : List CellEndpoint := screenA230300Rows02688_02720++screenA230300Rows02720_02752
theorem screenA230300Block02688_02752 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02688 screenA230300Boundary02752 screenA230300Rows02688_02752 :=
  screenA230300Block02688_02720.append screenA230300Block02720_02752

def screenA230300Rows02752_02816 : List CellEndpoint := screenA230300Rows02752_02784++screenA230300Rows02784_02816
theorem screenA230300Block02752_02816 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02752 screenA230300Boundary02816 screenA230300Rows02752_02816 :=
  screenA230300Block02752_02784.append screenA230300Block02784_02816

def screenA230300Rows02688_02816 : List CellEndpoint := screenA230300Rows02688_02752++screenA230300Rows02752_02816
theorem screenA230300Block02688_02816 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02688 screenA230300Boundary02816 screenA230300Rows02688_02816 :=
  screenA230300Block02688_02752.append screenA230300Block02752_02816

def screenA230300Rows02560_02816 : List CellEndpoint := screenA230300Rows02560_02688++screenA230300Rows02688_02816
theorem screenA230300Block02560_02816 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02560 screenA230300Boundary02816 screenA230300Rows02560_02816 :=
  screenA230300Block02560_02688.append screenA230300Block02688_02816

def screenA230300Rows02816_02880 : List CellEndpoint := screenA230300Rows02816_02848++screenA230300Rows02848_02880
theorem screenA230300Block02816_02880 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02816 screenA230300Boundary02880 screenA230300Rows02816_02880 :=
  screenA230300Block02816_02848.append screenA230300Block02848_02880

def screenA230300Rows02880_02944 : List CellEndpoint := screenA230300Rows02880_02912++screenA230300Rows02912_02944
theorem screenA230300Block02880_02944 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02880 screenA230300Boundary02944 screenA230300Rows02880_02944 :=
  screenA230300Block02880_02912.append screenA230300Block02912_02944

def screenA230300Rows02816_02944 : List CellEndpoint := screenA230300Rows02816_02880++screenA230300Rows02880_02944
theorem screenA230300Block02816_02944 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02816 screenA230300Boundary02944 screenA230300Rows02816_02944 :=
  screenA230300Block02816_02880.append screenA230300Block02880_02944

def screenA230300Rows02944_03008 : List CellEndpoint := screenA230300Rows02944_02976++screenA230300Rows02976_03008
theorem screenA230300Block02944_03008 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02944 screenA230300Boundary03008 screenA230300Rows02944_03008 :=
  screenA230300Block02944_02976.append screenA230300Block02976_03008

def screenA230300Rows03008_03072 : List CellEndpoint := screenA230300Rows03008_03040++screenA230300Rows03040_03072
theorem screenA230300Block03008_03072 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03008 screenA230300Boundary03072 screenA230300Rows03008_03072 :=
  screenA230300Block03008_03040.append screenA230300Block03040_03072

def screenA230300Rows02944_03072 : List CellEndpoint := screenA230300Rows02944_03008++screenA230300Rows03008_03072
theorem screenA230300Block02944_03072 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02944 screenA230300Boundary03072 screenA230300Rows02944_03072 :=
  screenA230300Block02944_03008.append screenA230300Block03008_03072

def screenA230300Rows02816_03072 : List CellEndpoint := screenA230300Rows02816_02944++screenA230300Rows02944_03072
theorem screenA230300Block02816_03072 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02816 screenA230300Boundary03072 screenA230300Rows02816_03072 :=
  screenA230300Block02816_02944.append screenA230300Block02944_03072

def screenA230300Rows02560_03072 : List CellEndpoint := screenA230300Rows02560_02816++screenA230300Rows02816_03072
theorem screenA230300Block02560_03072 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02560 screenA230300Boundary03072 screenA230300Rows02560_03072 :=
  screenA230300Block02560_02816.append screenA230300Block02816_03072

end V8.RealModel.ScreenGrid
