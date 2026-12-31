import V8Math.ScreenB592400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB592400Rows04096_04128 : List CellEndpoint := [
  ⟨4188921,4431960⟩,
  ⟨4188810,4431854⟩,
  ⟨4188700,4431749⟩,
  ⟨4188589,4431644⟩,
  ⟨4188478,4431539⟩,
  ⟨4188367,4431434⟩,
  ⟨4188257,4431329⟩,
  ⟨4188146,4431223⟩,
  ⟨4188036,4431118⟩,
  ⟨4187925,4431013⟩,
  ⟨4187814,4430908⟩,
  ⟨4187704,4430803⟩,
  ⟨4187593,4430698⟩,
  ⟨4187483,4430593⟩,
  ⟨4187372,4430488⟩,
  ⟨4187262,4430383⟩,
  ⟨4187152,4430279⟩,
  ⟨4187041,4430174⟩,
  ⟨4186931,4430069⟩,
  ⟨4186820,4429964⟩,
  ⟨4186710,4429859⟩,
  ⟨4186600,4429754⟩,
  ⟨4186490,4429650⟩,
  ⟨4186379,4429545⟩,
  ⟨4186269,4429440⟩,
  ⟨4186159,4429336⟩,
  ⟨4186049,4429231⟩,
  ⟨4185939,4429126⟩,
  ⟨4185828,4429022⟩,
  ⟨4185718,4428917⟩,
  ⟨4185608,4428812⟩,
  ⟨4185498,4428708⟩
]

theorem screenB592400Block04096_04128 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04096 screenB592400Boundary04128 screenB592400Rows04096_04128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 4096 screenB592400Rows04096_04128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows04128_04160 : List CellEndpoint := [
  ⟨4185388,4428603⟩,
  ⟨4185278,4428499⟩,
  ⟨4185168,4428394⟩,
  ⟨4185058,4428290⟩,
  ⟨4184948,4428185⟩,
  ⟨4184838,4428081⟩,
  ⟨4184728,4427977⟩,
  ⟨4184619,4427872⟩,
  ⟨4184509,4427768⟩,
  ⟨4184399,4427664⟩,
  ⟨4184289,4427559⟩,
  ⟨4184179,4427455⟩,
  ⟨4184070,4427351⟩,
  ⟨4183960,4427247⟩,
  ⟨4183850,4427142⟩,
  ⟨4183741,4427038⟩,
  ⟨4183631,4426934⟩,
  ⟨4183521,4426830⟩,
  ⟨4183412,4426726⟩,
  ⟨4183302,4426622⟩,
  ⟨4183192,4426518⟩,
  ⟨4183083,4426414⟩,
  ⟨4182973,4426310⟩,
  ⟨4182864,4426206⟩,
  ⟨4182755,4426102⟩,
  ⟨4182645,4425998⟩,
  ⟨4182536,4425894⟩,
  ⟨4182426,4425790⟩,
  ⟨4182317,4425686⟩,
  ⟨4182208,4425582⟩,
  ⟨4182098,4425478⟩,
  ⟨4181989,4425374⟩
]

theorem screenB592400Block04128_04160 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04128 screenB592400Boundary04160 screenB592400Rows04128_04160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 4128 screenB592400Rows04128_04160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows04160_04192 : List CellEndpoint := [
  ⟨4181880,4425271⟩,
  ⟨4181770,4425167⟩,
  ⟨4181661,4425063⟩,
  ⟨4181552,4424959⟩,
  ⟨4181443,4424856⟩,
  ⟨4181334,4424752⟩,
  ⟨4181225,4424648⟩,
  ⟨4181115,4424545⟩,
  ⟨4181006,4424441⟩,
  ⟨4180897,4424338⟩,
  ⟨4180788,4424234⟩,
  ⟨4180679,4424130⟩,
  ⟨4180570,4424027⟩,
  ⟨4180461,4423923⟩,
  ⟨4180352,4423820⟩,
  ⟨4180243,4423717⟩,
  ⟨4180135,4423613⟩,
  ⟨4180026,4423510⟩,
  ⟨4179917,4423406⟩,
  ⟨4179808,4423303⟩,
  ⟨4179699,4423200⟩,
  ⟨4179590,4423096⟩,
  ⟨4179482,4422993⟩,
  ⟨4179373,4422890⟩,
  ⟨4179264,4422786⟩,
  ⟨4179156,4422683⟩,
  ⟨4179047,4422580⟩,
  ⟨4178938,4422477⟩,
  ⟨4178830,4422374⟩,
  ⟨4178721,4422271⟩,
  ⟨4178613,4422167⟩,
  ⟨4178504,4422064⟩
]

theorem screenB592400Block04160_04192 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04160 screenB592400Boundary04192 screenB592400Rows04160_04192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 4160 screenB592400Rows04160_04192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows04192_04224 : List CellEndpoint := [
  ⟨4178395,4421961⟩,
  ⟨4178287,4421858⟩,
  ⟨4178179,4421755⟩,
  ⟨4178070,4421652⟩,
  ⟨4177962,4421549⟩,
  ⟨4177853,4421446⟩,
  ⟨4177745,4421343⟩,
  ⟨4177637,4421240⟩,
  ⟨4177528,4421137⟩,
  ⟨4177420,4421035⟩,
  ⟨4177312,4420932⟩,
  ⟨4177203,4420829⟩,
  ⟨4177095,4420726⟩,
  ⟨4176987,4420623⟩,
  ⟨4176879,4420521⟩,
  ⟨4176770,4420418⟩,
  ⟨4176662,4420315⟩,
  ⟨4176554,4420212⟩,
  ⟨4176446,4420110⟩,
  ⟨4176338,4420007⟩,
  ⟨4176230,4419905⟩,
  ⟨4176122,4419802⟩,
  ⟨4176014,4419699⟩,
  ⟨4175906,4419597⟩,
  ⟨4175798,4419494⟩,
  ⟨4175690,4419392⟩,
  ⟨4175582,4419289⟩,
  ⟨4175474,4419187⟩,
  ⟨4175366,4419084⟩,
  ⟨4175259,4418982⟩,
  ⟨4175151,4418879⟩,
  ⟨4175043,4418777⟩
]

theorem screenB592400Block04192_04224 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04192 screenB592400Boundary04224 screenB592400Rows04192_04224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 4192 screenB592400Rows04192_04224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows04224_04256 : List CellEndpoint := [
  ⟨4174935,4418675⟩,
  ⟨4174827,4418572⟩,
  ⟨4174720,4418470⟩,
  ⟨4174612,4418368⟩,
  ⟨4174504,4418266⟩,
  ⟨4174397,4418163⟩,
  ⟨4174289,4418061⟩,
  ⟨4174181,4417959⟩,
  ⟨4174074,4417857⟩,
  ⟨4173966,4417754⟩,
  ⟨4173859,4417652⟩,
  ⟨4173751,4417550⟩,
  ⟨4173644,4417448⟩,
  ⟨4173536,4417346⟩,
  ⟨4173429,4417244⟩,
  ⟨4173321,4417142⟩,
  ⟨4173214,4417040⟩,
  ⟨4173106,4416938⟩,
  ⟨4172999,4416836⟩,
  ⟨4172892,4416734⟩,
  ⟨4172784,4416632⟩,
  ⟨4172677,4416530⟩,
  ⟨4172570,4416428⟩,
  ⟨4172463,4416327⟩,
  ⟨4172355,4416225⟩,
  ⟨4172248,4416123⟩,
  ⟨4172141,4416021⟩,
  ⟨4172034,4415919⟩,
  ⟨4171927,4415818⟩,
  ⟨4171820,4415716⟩,
  ⟨4171712,4415614⟩,
  ⟨4171605,4415512⟩
]

theorem screenB592400Block04224_04256 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04224 screenB592400Boundary04256 screenB592400Rows04224_04256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 4224 screenB592400Rows04224_04256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows04256_04288 : List CellEndpoint := [
  ⟨4171498,4415411⟩,
  ⟨4171391,4415309⟩,
  ⟨4171284,4415208⟩,
  ⟨4171177,4415106⟩,
  ⟨4171070,4415004⟩,
  ⟨4170963,4414903⟩,
  ⟨4170857,4414801⟩,
  ⟨4170750,4414700⟩,
  ⟨4170643,4414598⟩,
  ⟨4170536,4414497⟩,
  ⟨4170429,4414395⟩,
  ⟨4170322,4414294⟩,
  ⟨4170216,4414193⟩,
  ⟨4170109,4414091⟩,
  ⟨4170002,4413990⟩,
  ⟨4169895,4413889⟩,
  ⟨4169789,4413787⟩,
  ⟨4169682,4413686⟩,
  ⟨4169575,4413585⟩,
  ⟨4169469,4413483⟩,
  ⟨4169362,4413382⟩,
  ⟨4169256,4413281⟩,
  ⟨4169149,4413180⟩,
  ⟨4169042,4413079⟩,
  ⟨4168936,4412978⟩,
  ⟨4168829,4412876⟩,
  ⟨4168723,4412775⟩,
  ⟨4168617,4412674⟩,
  ⟨4168510,4412573⟩,
  ⟨4168404,4412472⟩,
  ⟨4168297,4412371⟩,
  ⟨4168191,4412270⟩
]

theorem screenB592400Block04256_04288 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04256 screenB592400Boundary04288 screenB592400Rows04256_04288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 4256 screenB592400Rows04256_04288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows04288_04320 : List CellEndpoint := [
  ⟨4168085,4412169⟩,
  ⟨4167978,4412068⟩,
  ⟨4167872,4411967⟩,
  ⟨4167766,4411866⟩,
  ⟨4167660,4411766⟩,
  ⟨4167553,4411665⟩,
  ⟨4167447,4411564⟩,
  ⟨4167341,4411463⟩,
  ⟨4167235,4411362⟩,
  ⟨4167129,4411261⟩,
  ⟨4167023,4411161⟩,
  ⟨4166917,4411060⟩,
  ⟨4166810,4410959⟩,
  ⟨4166704,4410859⟩,
  ⟨4166598,4410758⟩,
  ⟨4166492,4410657⟩,
  ⟨4166386,4410557⟩,
  ⟨4166281,4410456⟩,
  ⟨4166175,4410355⟩,
  ⟨4166069,4410255⟩,
  ⟨4165963,4410154⟩,
  ⟨4165857,4410054⟩,
  ⟨4165751,4409953⟩,
  ⟨4165645,4409853⟩,
  ⟨4165539,4409752⟩,
  ⟨4165434,4409652⟩,
  ⟨4165328,4409551⟩,
  ⟨4165222,4409451⟩,
  ⟨4165117,4409351⟩,
  ⟨4165011,4409250⟩,
  ⟨4164905,4409150⟩,
  ⟨4164800,4409050⟩
]

theorem screenB592400Block04288_04320 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04288 screenB592400Boundary04320 screenB592400Rows04288_04320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 4288 screenB592400Rows04288_04320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows04320_04352 : List CellEndpoint := [
  ⟨4164694,4408949⟩,
  ⟨4164588,4408849⟩,
  ⟨4164483,4408749⟩,
  ⟨4164377,4408649⟩,
  ⟨4164272,4408549⟩,
  ⟨4164166,4408448⟩,
  ⟨4164061,4408348⟩,
  ⟨4163955,4408248⟩,
  ⟨4163850,4408148⟩,
  ⟨4163744,4408048⟩,
  ⟨4163639,4407948⟩,
  ⟨4163534,4407848⟩,
  ⟨4163428,4407748⟩,
  ⟨4163323,4407648⟩,
  ⟨4163218,4407548⟩,
  ⟨4163112,4407448⟩,
  ⟨4163007,4407348⟩,
  ⟨4162902,4407248⟩,
  ⟨4162797,4407148⟩,
  ⟨4162691,4407048⟩,
  ⟨4162586,4406948⟩,
  ⟨4162481,4406848⟩,
  ⟨4162376,4406748⟩,
  ⟨4162271,4406649⟩,
  ⟨4162166,4406549⟩,
  ⟨4162061,4406449⟩,
  ⟨4161956,4406349⟩,
  ⟨4161850,4406250⟩,
  ⟨4161745,4406150⟩,
  ⟨4161641,4406050⟩,
  ⟨4161536,4405951⟩,
  ⟨4161431,4405851⟩
]

theorem screenB592400Block04320_04352 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04320 screenB592400Boundary04352 screenB592400Rows04320_04352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 4320 screenB592400Rows04320_04352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows04352_04384 : List CellEndpoint := [
  ⟨4161326,4405751⟩,
  ⟨4161221,4405652⟩,
  ⟨4161116,4405552⟩,
  ⟨4161011,4405453⟩,
  ⟨4160906,4405353⟩,
  ⟨4160801,4405254⟩,
  ⟨4160697,4405154⟩,
  ⟨4160592,4405055⟩,
  ⟨4160487,4404955⟩,
  ⟨4160382,4404856⟩,
  ⟨4160278,4404756⟩,
  ⟨4160173,4404657⟩,
  ⟨4160068,4404558⟩,
  ⟨4159964,4404458⟩,
  ⟨4159859,4404359⟩,
  ⟨4159754,4404260⟩,
  ⟨4159650,4404160⟩,
  ⟨4159545,4404061⟩,
  ⟨4159441,4403962⟩,
  ⟨4159336,4403863⟩,
  ⟨4159232,4403763⟩,
  ⟨4159127,4403664⟩,
  ⟨4159023,4403565⟩,
  ⟨4158918,4403466⟩,
  ⟨4158814,4403367⟩,
  ⟨4158710,4403268⟩,
  ⟨4158605,4403169⟩,
  ⟨4158501,4403070⟩,
  ⟨4158397,4402971⟩,
  ⟨4158292,4402872⟩,
  ⟨4158188,4402773⟩,
  ⟨4158084,4402674⟩
]

theorem screenB592400Block04352_04384 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04352 screenB592400Boundary04384 screenB592400Rows04352_04384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 4352 screenB592400Rows04352_04384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows04384_04416 : List CellEndpoint := [
  ⟨4157980,4402575⟩,
  ⟨4157875,4402476⟩,
  ⟨4157771,4402377⟩,
  ⟨4157667,4402278⟩,
  ⟨4157563,4402179⟩,
  ⟨4157459,4402080⟩,
  ⟨4157355,4401981⟩,
  ⟨4157251,4401882⟩,
  ⟨4157147,4401784⟩,
  ⟨4157043,4401685⟩,
  ⟨4156939,4401586⟩,
  ⟨4156835,4401487⟩,
  ⟨4156731,4401389⟩,
  ⟨4156627,4401290⟩,
  ⟨4156523,4401191⟩,
  ⟨4156419,4401093⟩,
  ⟨4156315,4400994⟩,
  ⟨4156211,4400896⟩,
  ⟨4156107,4400797⟩,
  ⟨4156003,4400698⟩,
  ⟨4155900,4400600⟩,
  ⟨4155796,4400501⟩,
  ⟨4155692,4400403⟩,
  ⟨4155588,4400304⟩,
  ⟨4155485,4400206⟩,
  ⟨4155381,4400107⟩,
  ⟨4155277,4400009⟩,
  ⟨4155173,4399911⟩,
  ⟨4155070,4399812⟩,
  ⟨4154966,4399714⟩,
  ⟨4154863,4399615⟩,
  ⟨4154759,4399517⟩
]

theorem screenB592400Block04384_04416 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04384 screenB592400Boundary04416 screenB592400Rows04384_04416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 4384 screenB592400Rows04384_04416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows04416_04448 : List CellEndpoint := [
  ⟨4154656,4399419⟩,
  ⟨4154552,4399321⟩,
  ⟨4154448,4399222⟩,
  ⟨4154345,4399124⟩,
  ⟨4154242,4399026⟩,
  ⟨4154138,4398928⟩,
  ⟨4154035,4398829⟩,
  ⟨4153931,4398731⟩,
  ⟨4153828,4398633⟩,
  ⟨4153725,4398535⟩,
  ⟨4153621,4398437⟩,
  ⟨4153518,4398339⟩,
  ⟨4153415,4398241⟩,
  ⟨4153311,4398143⟩,
  ⟨4153208,4398045⟩,
  ⟨4153105,4397947⟩,
  ⟨4153002,4397849⟩,
  ⟨4152898,4397751⟩,
  ⟨4152795,4397653⟩,
  ⟨4152692,4397555⟩,
  ⟨4152589,4397457⟩,
  ⟨4152486,4397359⟩,
  ⟨4152383,4397261⟩,
  ⟨4152280,4397163⟩,
  ⟨4152177,4397066⟩,
  ⟨4152074,4396968⟩,
  ⟨4151971,4396870⟩,
  ⟨4151868,4396772⟩,
  ⟨4151765,4396675⟩,
  ⟨4151662,4396577⟩,
  ⟨4151559,4396479⟩,
  ⟨4151456,4396382⟩
]

theorem screenB592400Block04416_04448 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04416 screenB592400Boundary04448 screenB592400Rows04416_04448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 4416 screenB592400Rows04416_04448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows04448_04480 : List CellEndpoint := [
  ⟨4151353,4396284⟩,
  ⟨4151250,4396186⟩,
  ⟨4151147,4396089⟩,
  ⟨4151044,4395991⟩,
  ⟨4150942,4395893⟩,
  ⟨4150839,4395796⟩,
  ⟨4150736,4395698⟩,
  ⟨4150633,4395601⟩,
  ⟨4150531,4395503⟩,
  ⟨4150428,4395406⟩,
  ⟨4150325,4395308⟩,
  ⟨4150223,4395211⟩,
  ⟨4150120,4395114⟩,
  ⟨4150017,4395016⟩,
  ⟨4149915,4394919⟩,
  ⟨4149812,4394821⟩,
  ⟨4149710,4394724⟩,
  ⟨4149607,4394627⟩,
  ⟨4149505,4394529⟩,
  ⟨4149402,4394432⟩,
  ⟨4149300,4394335⟩,
  ⟨4149197,4394238⟩,
  ⟨4149095,4394140⟩,
  ⟨4148992,4394043⟩,
  ⟨4148890,4393946⟩,
  ⟨4148788,4393849⟩,
  ⟨4148685,4393752⟩,
  ⟨4148583,4393655⟩,
  ⟨4148481,4393558⟩,
  ⟨4148378,4393460⟩,
  ⟨4148276,4393363⟩,
  ⟨4148174,4393266⟩
]

theorem screenB592400Block04448_04480 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04448 screenB592400Boundary04480 screenB592400Rows04448_04480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 4448 screenB592400Rows04448_04480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows04480_04512 : List CellEndpoint := [
  ⟨4148072,4393169⟩,
  ⟨4147970,4393072⟩,
  ⟨4147867,4392975⟩,
  ⟨4147765,4392878⟩,
  ⟨4147663,4392781⟩,
  ⟨4147561,4392684⟩,
  ⟨4147459,4392588⟩,
  ⟨4147357,4392491⟩,
  ⟨4147255,4392394⟩,
  ⟨4147153,4392297⟩,
  ⟨4147051,4392200⟩,
  ⟨4146949,4392103⟩,
  ⟨4146847,4392007⟩,
  ⟨4146745,4391910⟩,
  ⟨4146643,4391813⟩,
  ⟨4146541,4391716⟩,
  ⟨4146439,4391620⟩,
  ⟨4146337,4391523⟩,
  ⟨4146235,4391426⟩,
  ⟨4146134,4391330⟩,
  ⟨4146032,4391233⟩,
  ⟨4145930,4391136⟩,
  ⟨4145828,4391040⟩,
  ⟨4145726,4390943⟩,
  ⟨4145625,4390847⟩,
  ⟨4145523,4390750⟩,
  ⟨4145421,4390654⟩,
  ⟨4145320,4390557⟩,
  ⟨4145218,4390461⟩,
  ⟨4145116,4390364⟩,
  ⟨4145015,4390268⟩,
  ⟨4144913,4390171⟩
]

theorem screenB592400Block04480_04512 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04480 screenB592400Boundary04512 screenB592400Rows04480_04512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 4480 screenB592400Rows04480_04512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows04512_04544 : List CellEndpoint := [
  ⟨4144812,4390075⟩,
  ⟨4144710,4389979⟩,
  ⟨4144608,4389882⟩,
  ⟨4144507,4389786⟩,
  ⟨4144406,4389689⟩,
  ⟨4144304,4389593⟩,
  ⟨4144203,4389497⟩,
  ⟨4144101,4389401⟩,
  ⟨4144000,4389304⟩,
  ⟨4143898,4389208⟩,
  ⟨4143797,4389112⟩,
  ⟨4143696,4389016⟩,
  ⟨4143594,4388920⟩,
  ⟨4143493,4388823⟩,
  ⟨4143392,4388727⟩,
  ⟨4143290,4388631⟩,
  ⟨4143189,4388535⟩,
  ⟨4143088,4388439⟩,
  ⟨4142987,4388343⟩,
  ⟨4142886,4388247⟩,
  ⟨4142784,4388151⟩,
  ⟨4142683,4388055⟩,
  ⟨4142582,4387959⟩,
  ⟨4142481,4387863⟩,
  ⟨4142380,4387767⟩,
  ⟨4142279,4387671⟩,
  ⟨4142178,4387575⟩,
  ⟨4142077,4387479⟩,
  ⟨4141976,4387384⟩,
  ⟨4141875,4387288⟩,
  ⟨4141774,4387192⟩,
  ⟨4141673,4387096⟩
]

theorem screenB592400Block04512_04544 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04512 screenB592400Boundary04544 screenB592400Rows04512_04544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 4512 screenB592400Rows04512_04544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows04544_04576 : List CellEndpoint := [
  ⟨4141572,4387000⟩,
  ⟨4141471,4386905⟩,
  ⟨4141370,4386809⟩,
  ⟨4141269,4386713⟩,
  ⟨4141169,4386617⟩,
  ⟨4141068,4386522⟩,
  ⟨4140967,4386426⟩,
  ⟨4140866,4386330⟩,
  ⟨4140765,4386235⟩,
  ⟨4140665,4386139⟩,
  ⟨4140564,4386044⟩,
  ⟨4140463,4385948⟩,
  ⟨4140363,4385853⟩,
  ⟨4140262,4385757⟩,
  ⟨4140161,4385661⟩,
  ⟨4140061,4385566⟩,
  ⟨4139960,4385471⟩,
  ⟨4139859,4385375⟩,
  ⟨4139759,4385280⟩,
  ⟨4139658,4385184⟩,
  ⟨4139558,4385089⟩,
  ⟨4139457,4384993⟩,
  ⟨4139357,4384898⟩,
  ⟨4139256,4384803⟩,
  ⟨4139156,4384707⟩,
  ⟨4139055,4384612⟩,
  ⟨4138955,4384517⟩,
  ⟨4138855,4384422⟩,
  ⟨4138754,4384326⟩,
  ⟨4138654,4384231⟩,
  ⟨4138554,4384136⟩,
  ⟨4138453,4384041⟩
]

theorem screenB592400Block04544_04576 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04544 screenB592400Boundary04576 screenB592400Rows04544_04576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 4544 screenB592400Rows04544_04576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows04576_04608 : List CellEndpoint := [
  ⟨4138353,4383946⟩,
  ⟨4138253,4383850⟩,
  ⟨4138153,4383755⟩,
  ⟨4138052,4383660⟩,
  ⟨4137952,4383565⟩,
  ⟨4137852,4383470⟩,
  ⟨4137752,4383375⟩,
  ⟨4137652,4383280⟩,
  ⟨4137551,4383185⟩,
  ⟨4137451,4383090⟩,
  ⟨4137351,4382995⟩,
  ⟨4137251,4382900⟩,
  ⟨4137151,4382805⟩,
  ⟨4137051,4382710⟩,
  ⟨4136951,4382615⟩,
  ⟨4136851,4382520⟩,
  ⟨4136751,4382425⟩,
  ⟨4136651,4382330⟩,
  ⟨4136551,4382236⟩,
  ⟨4136451,4382141⟩,
  ⟨4136351,4382046⟩,
  ⟨4136252,4381951⟩,
  ⟨4136152,4381857⟩,
  ⟨4136052,4381762⟩,
  ⟨4135952,4381667⟩,
  ⟨4135852,4381572⟩,
  ⟨4135752,4381478⟩,
  ⟨4135653,4381383⟩,
  ⟨4135553,4381288⟩,
  ⟨4135453,4381194⟩,
  ⟨4135353,4381099⟩,
  ⟨4135254,4381005⟩
]

theorem screenB592400Block04576_04608 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04576 screenB592400Boundary04608 screenB592400Rows04576_04608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 4576 screenB592400Rows04576_04608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows04608_04640 : List CellEndpoint := [
  ⟨4135154,4380910⟩,
  ⟨4135055,4380815⟩,
  ⟨4134955,4380721⟩,
  ⟨4134855,4380626⟩,
  ⟨4134756,4380532⟩,
  ⟨4134656,4380437⟩,
  ⟨4134557,4380343⟩,
  ⟨4134457,4380249⟩,
  ⟨4134358,4380154⟩,
  ⟨4134258,4380060⟩,
  ⟨4134159,4379965⟩,
  ⟨4134059,4379871⟩,
  ⟨4133960,4379777⟩,
  ⟨4133860,4379682⟩,
  ⟨4133761,4379588⟩,
  ⟨4133662,4379494⟩,
  ⟨4133562,4379399⟩,
  ⟨4133463,4379305⟩,
  ⟨4133364,4379211⟩,
  ⟨4133264,4379117⟩,
  ⟨4133165,4379022⟩,
  ⟨4133066,4378928⟩,
  ⟨4132966,4378834⟩,
  ⟨4132867,4378740⟩,
  ⟨4132768,4378646⟩,
  ⟨4132669,4378552⟩,
  ⟨4132570,4378458⟩,
  ⟨4132471,4378364⟩,
  ⟨4132371,4378270⟩,
  ⟨4132272,4378176⟩,
  ⟨4132173,4378082⟩,
  ⟨4132074,4377988⟩
]

theorem screenB592400Block04608_04640 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04608 screenB592400Boundary04640 screenB592400Rows04608_04640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 4608 screenB592400Rows04608_04640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows04640_04672 : List CellEndpoint := [
  ⟨4131975,4377894⟩,
  ⟨4131876,4377800⟩,
  ⟨4131777,4377706⟩,
  ⟨4131678,4377612⟩,
  ⟨4131579,4377518⟩,
  ⟨4131480,4377424⟩,
  ⟨4131381,4377330⟩,
  ⟨4131282,4377236⟩,
  ⟨4131184,4377142⟩,
  ⟨4131085,4377049⟩,
  ⟨4130986,4376955⟩,
  ⟨4130887,4376861⟩,
  ⟨4130788,4376767⟩,
  ⟨4130689,4376674⟩,
  ⟨4130591,4376580⟩,
  ⟨4130492,4376486⟩,
  ⟨4130393,4376392⟩,
  ⟨4130294,4376299⟩,
  ⟨4130196,4376205⟩,
  ⟨4130097,4376111⟩,
  ⟨4129998,4376018⟩,
  ⟨4129900,4375924⟩,
  ⟨4129801,4375831⟩,
  ⟨4129702,4375737⟩,
  ⟨4129604,4375644⟩,
  ⟨4129505,4375550⟩,
  ⟨4129407,4375457⟩,
  ⟨4129308,4375363⟩,
  ⟨4129210,4375270⟩,
  ⟨4129111,4375176⟩,
  ⟨4129013,4375083⟩,
  ⟨4128914,4374989⟩
]

theorem screenB592400Block04640_04672 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04640 screenB592400Boundary04672 screenB592400Rows04640_04672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 4640 screenB592400Rows04640_04672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows04672_04704 : List CellEndpoint := [
  ⟨4128816,4374896⟩,
  ⟨4128717,4374803⟩,
  ⟨4128619,4374709⟩,
  ⟨4128521,4374616⟩,
  ⟨4128422,4374523⟩,
  ⟨4128324,4374429⟩,
  ⟨4128226,4374336⟩,
  ⟨4128127,4374243⟩,
  ⟨4128029,4374149⟩,
  ⟨4127931,4374056⟩,
  ⟨4127833,4373963⟩,
  ⟨4127734,4373870⟩,
  ⟨4127636,4373777⟩,
  ⟨4127538,4373684⟩,
  ⟨4127440,4373590⟩,
  ⟨4127342,4373497⟩,
  ⟨4127243,4373404⟩,
  ⟨4127145,4373311⟩,
  ⟨4127047,4373218⟩,
  ⟨4126949,4373125⟩,
  ⟨4126851,4373032⟩,
  ⟨4126753,4372939⟩,
  ⟨4126655,4372846⟩,
  ⟨4126557,4372753⟩,
  ⟨4126459,4372660⟩,
  ⟨4126361,4372567⟩,
  ⟨4126263,4372474⟩,
  ⟨4126165,4372381⟩,
  ⟨4126067,4372288⟩,
  ⟨4125969,4372195⟩,
  ⟨4125872,4372103⟩,
  ⟨4125774,4372010⟩
]

theorem screenB592400Block04672_04704 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04672 screenB592400Boundary04704 screenB592400Rows04672_04704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 4672 screenB592400Rows04672_04704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows04704_04736 : List CellEndpoint := [
  ⟨4125676,4371917⟩,
  ⟨4125578,4371824⟩,
  ⟨4125480,4371731⟩,
  ⟨4125382,4371639⟩,
  ⟨4125285,4371546⟩,
  ⟨4125187,4371453⟩,
  ⟨4125089,4371360⟩,
  ⟨4124992,4371268⟩,
  ⟨4124894,4371175⟩,
  ⟨4124796,4371082⟩,
  ⟨4124699,4370990⟩,
  ⟨4124601,4370897⟩,
  ⟨4124503,4370805⟩,
  ⟨4124406,4370712⟩,
  ⟨4124308,4370619⟩,
  ⟨4124211,4370527⟩,
  ⟨4124113,4370434⟩,
  ⟨4124016,4370342⟩,
  ⟨4123918,4370249⟩,
  ⟨4123821,4370157⟩,
  ⟨4123723,4370064⟩,
  ⟨4123626,4369972⟩,
  ⟨4123528,4369880⟩,
  ⟨4123431,4369787⟩,
  ⟨4123333,4369695⟩,
  ⟨4123236,4369602⟩,
  ⟨4123139,4369510⟩,
  ⟨4123041,4369418⟩,
  ⟨4122944,4369325⟩,
  ⟨4122847,4369233⟩,
  ⟨4122750,4369141⟩,
  ⟨4122652,4369049⟩
]

theorem screenB592400Block04704_04736 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04704 screenB592400Boundary04736 screenB592400Rows04704_04736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 4704 screenB592400Rows04704_04736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows04736_04768 : List CellEndpoint := [
  ⟨4122555,4368956⟩,
  ⟨4122458,4368864⟩,
  ⟨4122361,4368772⟩,
  ⟨4122263,4368680⟩,
  ⟨4122166,4368588⟩,
  ⟨4122069,4368495⟩,
  ⟨4121972,4368403⟩,
  ⟨4121875,4368311⟩,
  ⟨4121778,4368219⟩,
  ⟨4121681,4368127⟩,
  ⟨4121584,4368035⟩,
  ⟨4121487,4367943⟩,
  ⟨4121390,4367851⟩,
  ⟨4121293,4367759⟩,
  ⟨4121196,4367667⟩,
  ⟨4121099,4367575⟩,
  ⟨4121002,4367483⟩,
  ⟨4120905,4367391⟩,
  ⟨4120808,4367299⟩,
  ⟨4120711,4367207⟩,
  ⟨4120614,4367115⟩,
  ⟨4120517,4367023⟩,
  ⟨4120420,4366931⟩,
  ⟨4120324,4366840⟩,
  ⟨4120227,4366748⟩,
  ⟨4120130,4366656⟩,
  ⟨4120033,4366564⟩,
  ⟨4119937,4366472⟩,
  ⟨4119840,4366381⟩,
  ⟨4119743,4366289⟩,
  ⟨4119646,4366197⟩,
  ⟨4119550,4366106⟩
]

theorem screenB592400Block04736_04768 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04736 screenB592400Boundary04768 screenB592400Rows04736_04768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 4736 screenB592400Rows04736_04768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows04768_04800 : List CellEndpoint := [
  ⟨4119453,4366014⟩,
  ⟨4119356,4365922⟩,
  ⟨4119260,4365831⟩,
  ⟨4119163,4365739⟩,
  ⟨4119067,4365647⟩,
  ⟨4118970,4365556⟩,
  ⟨4118874,4365464⟩,
  ⟨4118777,4365373⟩,
  ⟨4118680,4365281⟩,
  ⟨4118584,4365190⟩,
  ⟨4118488,4365098⟩,
  ⟨4118391,4365007⟩,
  ⟨4118295,4364915⟩,
  ⟨4118198,4364824⟩,
  ⟨4118102,4364732⟩,
  ⟨4118005,4364641⟩,
  ⟨4117909,4364549⟩,
  ⟨4117813,4364458⟩,
  ⟨4117716,4364367⟩,
  ⟨4117620,4364275⟩,
  ⟨4117524,4364184⟩,
  ⟨4117428,4364093⟩,
  ⟨4117331,4364001⟩,
  ⟨4117235,4363910⟩,
  ⟨4117139,4363819⟩,
  ⟨4117043,4363727⟩,
  ⟨4116946,4363636⟩,
  ⟨4116850,4363545⟩,
  ⟨4116754,4363454⟩,
  ⟨4116658,4363363⟩,
  ⟨4116562,4363271⟩,
  ⟨4116466,4363180⟩
]

theorem screenB592400Block04768_04800 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04768 screenB592400Boundary04800 screenB592400Rows04768_04800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 4768 screenB592400Rows04768_04800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows04800_04832 : List CellEndpoint := [
  ⟨4116370,4363089⟩,
  ⟨4116274,4362998⟩,
  ⟨4116178,4362907⟩,
  ⟨4116082,4362816⟩,
  ⟨4115986,4362725⟩,
  ⟨4115890,4362634⟩,
  ⟨4115794,4362543⟩,
  ⟨4115698,4362452⟩,
  ⟨4115602,4362361⟩,
  ⟨4115506,4362270⟩,
  ⟨4115410,4362179⟩,
  ⟨4115314,4362088⟩,
  ⟨4115218,4361997⟩,
  ⟨4115122,4361906⟩,
  ⟨4115027,4361815⟩,
  ⟨4114931,4361724⟩,
  ⟨4114835,4361634⟩,
  ⟨4114739,4361543⟩,
  ⟨4114643,4361452⟩,
  ⟨4114548,4361361⟩,
  ⟨4114452,4361270⟩,
  ⟨4114356,4361180⟩,
  ⟨4114261,4361089⟩,
  ⟨4114165,4360998⟩,
  ⟨4114069,4360907⟩,
  ⟨4113974,4360817⟩,
  ⟨4113878,4360726⟩,
  ⟨4113783,4360635⟩,
  ⟨4113687,4360545⟩,
  ⟨4113591,4360454⟩,
  ⟨4113496,4360363⟩,
  ⟨4113400,4360273⟩
]

theorem screenB592400Block04800_04832 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04800 screenB592400Boundary04832 screenB592400Rows04800_04832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 4800 screenB592400Rows04800_04832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows04832_04864 : List CellEndpoint := [
  ⟨4113305,4360182⟩,
  ⟨4113209,4360092⟩,
  ⟨4113114,4360001⟩,
  ⟨4113018,4359911⟩,
  ⟨4112923,4359820⟩,
  ⟨4112828,4359730⟩,
  ⟨4112732,4359639⟩,
  ⟨4112637,4359549⟩,
  ⟨4112541,4359458⟩,
  ⟨4112446,4359368⟩,
  ⟨4112351,4359277⟩,
  ⟨4112255,4359187⟩,
  ⟨4112160,4359097⟩,
  ⟨4112065,4359006⟩,
  ⟨4111970,4358916⟩,
  ⟨4111874,4358826⟩,
  ⟨4111779,4358735⟩,
  ⟨4111684,4358645⟩,
  ⟨4111589,4358555⟩,
  ⟨4111494,4358465⟩,
  ⟨4111398,4358374⟩,
  ⟨4111303,4358284⟩,
  ⟨4111208,4358194⟩,
  ⟨4111113,4358104⟩,
  ⟨4111018,4358013⟩,
  ⟨4110923,4357923⟩,
  ⟨4110828,4357833⟩,
  ⟨4110733,4357743⟩,
  ⟨4110638,4357653⟩,
  ⟨4110543,4357563⟩,
  ⟨4110448,4357473⟩,
  ⟨4110353,4357383⟩
]

theorem screenB592400Block04832_04864 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04832 screenB592400Boundary04864 screenB592400Rows04832_04864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 4832 screenB592400Rows04832_04864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows04864_04896 : List CellEndpoint := [
  ⟨4110258,4357293⟩,
  ⟨4110163,4357203⟩,
  ⟨4110068,4357113⟩,
  ⟨4109973,4357023⟩,
  ⟨4109878,4356933⟩,
  ⟨4109784,4356843⟩,
  ⟨4109689,4356753⟩,
  ⟨4109594,4356663⟩,
  ⟨4109499,4356573⟩,
  ⟨4109404,4356483⟩,
  ⟨4109310,4356393⟩,
  ⟨4109215,4356303⟩,
  ⟨4109120,4356214⟩,
  ⟨4109025,4356124⟩,
  ⟨4108931,4356034⟩,
  ⟨4108836,4355944⟩,
  ⟨4108741,4355854⟩,
  ⟨4108647,4355765⟩,
  ⟨4108552,4355675⟩,
  ⟨4108458,4355585⟩,
  ⟨4108363,4355496⟩,
  ⟨4108268,4355406⟩,
  ⟨4108174,4355316⟩,
  ⟨4108079,4355227⟩,
  ⟨4107985,4355137⟩,
  ⟨4107890,4355047⟩,
  ⟨4107796,4354958⟩,
  ⟨4107701,4354868⟩,
  ⟨4107607,4354779⟩,
  ⟨4107512,4354689⟩,
  ⟨4107418,4354599⟩,
  ⟨4107324,4354510⟩
]

theorem screenB592400Block04864_04896 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04864 screenB592400Boundary04896 screenB592400Rows04864_04896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 4864 screenB592400Rows04864_04896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows04896_04928 : List CellEndpoint := [
  ⟨4107229,4354420⟩,
  ⟨4107135,4354331⟩,
  ⟨4107040,4354241⟩,
  ⟨4106946,4354152⟩,
  ⟨4106852,4354063⟩,
  ⟨4106758,4353973⟩,
  ⟨4106663,4353884⟩,
  ⟨4106569,4353794⟩,
  ⟨4106475,4353705⟩,
  ⟨4106381,4353616⟩,
  ⟨4106286,4353526⟩,
  ⟨4106192,4353437⟩,
  ⟨4106098,4353348⟩,
  ⟨4106004,4353258⟩,
  ⟨4105910,4353169⟩,
  ⟨4105816,4353080⟩,
  ⟨4105721,4352991⟩,
  ⟨4105627,4352901⟩,
  ⟨4105533,4352812⟩,
  ⟨4105439,4352723⟩,
  ⟨4105345,4352634⟩,
  ⟨4105251,4352545⟩,
  ⟨4105157,4352456⟩,
  ⟨4105063,4352366⟩,
  ⟨4104969,4352277⟩,
  ⟨4104875,4352188⟩,
  ⟨4104781,4352099⟩,
  ⟨4104687,4352010⟩,
  ⟨4104594,4351921⟩,
  ⟨4104500,4351832⟩,
  ⟨4104406,4351743⟩,
  ⟨4104312,4351654⟩
]

theorem screenB592400Block04896_04928 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04896 screenB592400Boundary04928 screenB592400Rows04896_04928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 4896 screenB592400Rows04896_04928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows04928_04960 : List CellEndpoint := [
  ⟨4104218,4351565⟩,
  ⟨4104124,4351476⟩,
  ⟨4104030,4351387⟩,
  ⟨4103937,4351298⟩,
  ⟨4103843,4351209⟩,
  ⟨4103749,4351120⟩,
  ⟨4103655,4351032⟩,
  ⟨4103562,4350943⟩,
  ⟨4103468,4350854⟩,
  ⟨4103374,4350765⟩,
  ⟨4103281,4350676⟩,
  ⟨4103187,4350587⟩,
  ⟨4103093,4350499⟩,
  ⟨4103000,4350410⟩,
  ⟨4102906,4350321⟩,
  ⟨4102813,4350232⟩,
  ⟨4102719,4350144⟩,
  ⟨4102626,4350055⟩,
  ⟨4102532,4349966⟩,
  ⟨4102439,4349878⟩,
  ⟨4102345,4349789⟩,
  ⟨4102252,4349700⟩,
  ⟨4102158,4349612⟩,
  ⟨4102065,4349523⟩,
  ⟨4101971,4349435⟩,
  ⟨4101878,4349346⟩,
  ⟨4101784,4349257⟩,
  ⟨4101691,4349169⟩,
  ⟨4101598,4349080⟩,
  ⟨4101504,4348992⟩,
  ⟨4101411,4348903⟩,
  ⟨4101318,4348815⟩
]

theorem screenB592400Block04928_04960 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04928 screenB592400Boundary04960 screenB592400Rows04928_04960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 4928 screenB592400Rows04928_04960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows04960_04992 : List CellEndpoint := [
  ⟨4101224,4348727⟩,
  ⟨4101131,4348638⟩,
  ⟨4101038,4348550⟩,
  ⟨4100945,4348461⟩,
  ⟨4100851,4348373⟩,
  ⟨4100758,4348284⟩,
  ⟨4100665,4348196⟩,
  ⟨4100572,4348108⟩,
  ⟨4100479,4348019⟩,
  ⟨4100386,4347931⟩,
  ⟨4100292,4347843⟩,
  ⟨4100199,4347755⟩,
  ⟨4100106,4347666⟩,
  ⟨4100013,4347578⟩,
  ⟨4099920,4347490⟩,
  ⟨4099827,4347402⟩,
  ⟨4099734,4347313⟩,
  ⟨4099641,4347225⟩,
  ⟨4099548,4347137⟩,
  ⟨4099455,4347049⟩,
  ⟨4099362,4346961⟩,
  ⟨4099269,4346873⟩,
  ⟨4099176,4346785⟩,
  ⟨4099083,4346697⟩,
  ⟨4098991,4346608⟩,
  ⟨4098898,4346520⟩,
  ⟨4098805,4346432⟩,
  ⟨4098712,4346344⟩,
  ⟨4098619,4346256⟩,
  ⟨4098526,4346168⟩,
  ⟨4098434,4346080⟩,
  ⟨4098341,4345992⟩
]

theorem screenB592400Block04960_04992 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04960 screenB592400Boundary04992 screenB592400Rows04960_04992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 4960 screenB592400Rows04960_04992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows04992_05024 : List CellEndpoint := [
  ⟨4098248,4345905⟩,
  ⟨4098155,4345817⟩,
  ⟨4098063,4345729⟩,
  ⟨4097970,4345641⟩,
  ⟨4097877,4345553⟩,
  ⟨4097785,4345465⟩,
  ⟨4097692,4345377⟩,
  ⟨4097599,4345289⟩,
  ⟨4097507,4345202⟩,
  ⟨4097414,4345114⟩,
  ⟨4097321,4345026⟩,
  ⟨4097229,4344938⟩,
  ⟨4097136,4344851⟩,
  ⟨4097044,4344763⟩,
  ⟨4096951,4344675⟩,
  ⟨4096859,4344587⟩,
  ⟨4096766,4344500⟩,
  ⟨4096674,4344412⟩,
  ⟨4096581,4344324⟩,
  ⟨4096489,4344237⟩,
  ⟨4096397,4344149⟩,
  ⟨4096304,4344062⟩,
  ⟨4096212,4343974⟩,
  ⟨4096119,4343886⟩,
  ⟨4096027,4343799⟩,
  ⟨4095935,4343711⟩,
  ⟨4095842,4343624⟩,
  ⟨4095750,4343536⟩,
  ⟨4095658,4343449⟩,
  ⟨4095565,4343361⟩,
  ⟨4095473,4343274⟩,
  ⟨4095381,4343186⟩
]

theorem screenB592400Block04992_05024 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04992 screenB592400Boundary05024 screenB592400Rows04992_05024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 4992 screenB592400Rows04992_05024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows05024_05056 : List CellEndpoint := [
  ⟨4095289,4343099⟩,
  ⟨4095197,4343012⟩,
  ⟨4095104,4342924⟩,
  ⟨4095012,4342837⟩,
  ⟨4094920,4342749⟩,
  ⟨4094828,4342662⟩,
  ⟨4094736,4342575⟩,
  ⟨4094644,4342487⟩,
  ⟨4094552,4342400⟩,
  ⟨4094460,4342313⟩,
  ⟨4094367,4342226⟩,
  ⟨4094275,4342138⟩,
  ⟨4094183,4342051⟩,
  ⟨4094091,4341964⟩,
  ⟨4093999,4341877⟩,
  ⟨4093907,4341789⟩,
  ⟨4093815,4341702⟩,
  ⟨4093723,4341615⟩,
  ⟨4093632,4341528⟩,
  ⟨4093540,4341441⟩,
  ⟨4093448,4341354⟩,
  ⟨4093356,4341267⟩,
  ⟨4093264,4341179⟩,
  ⟨4093172,4341092⟩,
  ⟨4093080,4341005⟩,
  ⟨4092989,4340918⟩,
  ⟨4092897,4340831⟩,
  ⟨4092805,4340744⟩,
  ⟨4092713,4340657⟩,
  ⟨4092621,4340570⟩,
  ⟨4092530,4340483⟩,
  ⟨4092438,4340396⟩
]

theorem screenB592400Block05024_05056 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05024 screenB592400Boundary05056 screenB592400Rows05024_05056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 5024 screenB592400Rows05024_05056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows05056_05088 : List CellEndpoint := [
  ⟨4092346,4340310⟩,
  ⟨4092255,4340223⟩,
  ⟨4092163,4340136⟩,
  ⟨4092071,4340049⟩,
  ⟨4091980,4339962⟩,
  ⟨4091888,4339875⟩,
  ⟨4091796,4339788⟩,
  ⟨4091705,4339701⟩,
  ⟨4091613,4339615⟩,
  ⟨4091522,4339528⟩,
  ⟨4091430,4339441⟩,
  ⟨4091339,4339354⟩,
  ⟨4091247,4339268⟩,
  ⟨4091156,4339181⟩,
  ⟨4091064,4339094⟩,
  ⟨4090973,4339007⟩,
  ⟨4090881,4338921⟩,
  ⟨4090790,4338834⟩,
  ⟨4090699,4338747⟩,
  ⟨4090607,4338661⟩,
  ⟨4090516,4338574⟩,
  ⟨4090424,4338488⟩,
  ⟨4090333,4338401⟩,
  ⟨4090242,4338314⟩,
  ⟨4090150,4338228⟩,
  ⟨4090059,4338141⟩,
  ⟨4089968,4338055⟩,
  ⟨4089877,4337968⟩,
  ⟨4089785,4337882⟩,
  ⟨4089694,4337795⟩,
  ⟨4089603,4337709⟩,
  ⟨4089512,4337622⟩
]

theorem screenB592400Block05056_05088 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05056 screenB592400Boundary05088 screenB592400Rows05056_05088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 5056 screenB592400Rows05056_05088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows05088_05120 : List CellEndpoint := [
  ⟨4089420,4337536⟩,
  ⟨4089329,4337450⟩,
  ⟨4089238,4337363⟩,
  ⟨4089147,4337277⟩,
  ⟨4089056,4337190⟩,
  ⟨4088965,4337104⟩,
  ⟨4088874,4337018⟩,
  ⟨4088783,4336931⟩,
  ⟨4088692,4336845⟩,
  ⟨4088601,4336759⟩,
  ⟨4088510,4336673⟩,
  ⟨4088419,4336586⟩,
  ⟨4088328,4336500⟩,
  ⟨4088237,4336414⟩,
  ⟨4088146,4336328⟩,
  ⟨4088055,4336241⟩,
  ⟨4087964,4336155⟩,
  ⟨4087873,4336069⟩,
  ⟨4087782,4335983⟩,
  ⟨4087691,4335897⟩,
  ⟨4087600,4335811⟩,
  ⟨4087509,4335725⟩,
  ⟨4087419,4335638⟩,
  ⟨4087328,4335552⟩,
  ⟨4087237,4335466⟩,
  ⟨4087146,4335380⟩,
  ⟨4087055,4335294⟩,
  ⟨4086965,4335208⟩,
  ⟨4086874,4335122⟩,
  ⟨4086783,4335036⟩,
  ⟨4086692,4334950⟩,
  ⟨4086602,4334864⟩
]

theorem screenB592400Block05088_05120 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05088 screenB592400Boundary05120 screenB592400Rows05088_05120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 5088 screenB592400Rows05088_05120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows04096_04160 : List CellEndpoint := screenB592400Rows04096_04128++screenB592400Rows04128_04160
theorem screenB592400Block04096_04160 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04096 screenB592400Boundary04160 screenB592400Rows04096_04160 :=
  screenB592400Block04096_04128.append screenB592400Block04128_04160

def screenB592400Rows04160_04224 : List CellEndpoint := screenB592400Rows04160_04192++screenB592400Rows04192_04224
theorem screenB592400Block04160_04224 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04160 screenB592400Boundary04224 screenB592400Rows04160_04224 :=
  screenB592400Block04160_04192.append screenB592400Block04192_04224

def screenB592400Rows04096_04224 : List CellEndpoint := screenB592400Rows04096_04160++screenB592400Rows04160_04224
theorem screenB592400Block04096_04224 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04096 screenB592400Boundary04224 screenB592400Rows04096_04224 :=
  screenB592400Block04096_04160.append screenB592400Block04160_04224

def screenB592400Rows04224_04288 : List CellEndpoint := screenB592400Rows04224_04256++screenB592400Rows04256_04288
theorem screenB592400Block04224_04288 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04224 screenB592400Boundary04288 screenB592400Rows04224_04288 :=
  screenB592400Block04224_04256.append screenB592400Block04256_04288

def screenB592400Rows04288_04352 : List CellEndpoint := screenB592400Rows04288_04320++screenB592400Rows04320_04352
theorem screenB592400Block04288_04352 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04288 screenB592400Boundary04352 screenB592400Rows04288_04352 :=
  screenB592400Block04288_04320.append screenB592400Block04320_04352

def screenB592400Rows04224_04352 : List CellEndpoint := screenB592400Rows04224_04288++screenB592400Rows04288_04352
theorem screenB592400Block04224_04352 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04224 screenB592400Boundary04352 screenB592400Rows04224_04352 :=
  screenB592400Block04224_04288.append screenB592400Block04288_04352

def screenB592400Rows04096_04352 : List CellEndpoint := screenB592400Rows04096_04224++screenB592400Rows04224_04352
theorem screenB592400Block04096_04352 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04096 screenB592400Boundary04352 screenB592400Rows04096_04352 :=
  screenB592400Block04096_04224.append screenB592400Block04224_04352

def screenB592400Rows04352_04416 : List CellEndpoint := screenB592400Rows04352_04384++screenB592400Rows04384_04416
theorem screenB592400Block04352_04416 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04352 screenB592400Boundary04416 screenB592400Rows04352_04416 :=
  screenB592400Block04352_04384.append screenB592400Block04384_04416

def screenB592400Rows04416_04480 : List CellEndpoint := screenB592400Rows04416_04448++screenB592400Rows04448_04480
theorem screenB592400Block04416_04480 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04416 screenB592400Boundary04480 screenB592400Rows04416_04480 :=
  screenB592400Block04416_04448.append screenB592400Block04448_04480

def screenB592400Rows04352_04480 : List CellEndpoint := screenB592400Rows04352_04416++screenB592400Rows04416_04480
theorem screenB592400Block04352_04480 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04352 screenB592400Boundary04480 screenB592400Rows04352_04480 :=
  screenB592400Block04352_04416.append screenB592400Block04416_04480

def screenB592400Rows04480_04544 : List CellEndpoint := screenB592400Rows04480_04512++screenB592400Rows04512_04544
theorem screenB592400Block04480_04544 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04480 screenB592400Boundary04544 screenB592400Rows04480_04544 :=
  screenB592400Block04480_04512.append screenB592400Block04512_04544

def screenB592400Rows04544_04608 : List CellEndpoint := screenB592400Rows04544_04576++screenB592400Rows04576_04608
theorem screenB592400Block04544_04608 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04544 screenB592400Boundary04608 screenB592400Rows04544_04608 :=
  screenB592400Block04544_04576.append screenB592400Block04576_04608

def screenB592400Rows04480_04608 : List CellEndpoint := screenB592400Rows04480_04544++screenB592400Rows04544_04608
theorem screenB592400Block04480_04608 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04480 screenB592400Boundary04608 screenB592400Rows04480_04608 :=
  screenB592400Block04480_04544.append screenB592400Block04544_04608

def screenB592400Rows04352_04608 : List CellEndpoint := screenB592400Rows04352_04480++screenB592400Rows04480_04608
theorem screenB592400Block04352_04608 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04352 screenB592400Boundary04608 screenB592400Rows04352_04608 :=
  screenB592400Block04352_04480.append screenB592400Block04480_04608

def screenB592400Rows04096_04608 : List CellEndpoint := screenB592400Rows04096_04352++screenB592400Rows04352_04608
theorem screenB592400Block04096_04608 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04096 screenB592400Boundary04608 screenB592400Rows04096_04608 :=
  screenB592400Block04096_04352.append screenB592400Block04352_04608

def screenB592400Rows04608_04672 : List CellEndpoint := screenB592400Rows04608_04640++screenB592400Rows04640_04672
theorem screenB592400Block04608_04672 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04608 screenB592400Boundary04672 screenB592400Rows04608_04672 :=
  screenB592400Block04608_04640.append screenB592400Block04640_04672

def screenB592400Rows04672_04736 : List CellEndpoint := screenB592400Rows04672_04704++screenB592400Rows04704_04736
theorem screenB592400Block04672_04736 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04672 screenB592400Boundary04736 screenB592400Rows04672_04736 :=
  screenB592400Block04672_04704.append screenB592400Block04704_04736

def screenB592400Rows04608_04736 : List CellEndpoint := screenB592400Rows04608_04672++screenB592400Rows04672_04736
theorem screenB592400Block04608_04736 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04608 screenB592400Boundary04736 screenB592400Rows04608_04736 :=
  screenB592400Block04608_04672.append screenB592400Block04672_04736

def screenB592400Rows04736_04800 : List CellEndpoint := screenB592400Rows04736_04768++screenB592400Rows04768_04800
theorem screenB592400Block04736_04800 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04736 screenB592400Boundary04800 screenB592400Rows04736_04800 :=
  screenB592400Block04736_04768.append screenB592400Block04768_04800

def screenB592400Rows04800_04864 : List CellEndpoint := screenB592400Rows04800_04832++screenB592400Rows04832_04864
theorem screenB592400Block04800_04864 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04800 screenB592400Boundary04864 screenB592400Rows04800_04864 :=
  screenB592400Block04800_04832.append screenB592400Block04832_04864

def screenB592400Rows04736_04864 : List CellEndpoint := screenB592400Rows04736_04800++screenB592400Rows04800_04864
theorem screenB592400Block04736_04864 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04736 screenB592400Boundary04864 screenB592400Rows04736_04864 :=
  screenB592400Block04736_04800.append screenB592400Block04800_04864

def screenB592400Rows04608_04864 : List CellEndpoint := screenB592400Rows04608_04736++screenB592400Rows04736_04864
theorem screenB592400Block04608_04864 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04608 screenB592400Boundary04864 screenB592400Rows04608_04864 :=
  screenB592400Block04608_04736.append screenB592400Block04736_04864

def screenB592400Rows04864_04928 : List CellEndpoint := screenB592400Rows04864_04896++screenB592400Rows04896_04928
theorem screenB592400Block04864_04928 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04864 screenB592400Boundary04928 screenB592400Rows04864_04928 :=
  screenB592400Block04864_04896.append screenB592400Block04896_04928

def screenB592400Rows04928_04992 : List CellEndpoint := screenB592400Rows04928_04960++screenB592400Rows04960_04992
theorem screenB592400Block04928_04992 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04928 screenB592400Boundary04992 screenB592400Rows04928_04992 :=
  screenB592400Block04928_04960.append screenB592400Block04960_04992

def screenB592400Rows04864_04992 : List CellEndpoint := screenB592400Rows04864_04928++screenB592400Rows04928_04992
theorem screenB592400Block04864_04992 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04864 screenB592400Boundary04992 screenB592400Rows04864_04992 :=
  screenB592400Block04864_04928.append screenB592400Block04928_04992

def screenB592400Rows04992_05056 : List CellEndpoint := screenB592400Rows04992_05024++screenB592400Rows05024_05056
theorem screenB592400Block04992_05056 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04992 screenB592400Boundary05056 screenB592400Rows04992_05056 :=
  screenB592400Block04992_05024.append screenB592400Block05024_05056

def screenB592400Rows05056_05120 : List CellEndpoint := screenB592400Rows05056_05088++screenB592400Rows05088_05120
theorem screenB592400Block05056_05120 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05056 screenB592400Boundary05120 screenB592400Rows05056_05120 :=
  screenB592400Block05056_05088.append screenB592400Block05088_05120

def screenB592400Rows04992_05120 : List CellEndpoint := screenB592400Rows04992_05056++screenB592400Rows05056_05120
theorem screenB592400Block04992_05120 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04992 screenB592400Boundary05120 screenB592400Rows04992_05120 :=
  screenB592400Block04992_05056.append screenB592400Block05056_05120

def screenB592400Rows04864_05120 : List CellEndpoint := screenB592400Rows04864_04992++screenB592400Rows04992_05120
theorem screenB592400Block04864_05120 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04864 screenB592400Boundary05120 screenB592400Rows04864_05120 :=
  screenB592400Block04864_04992.append screenB592400Block04992_05120

def screenB592400Rows04608_05120 : List CellEndpoint := screenB592400Rows04608_04864++screenB592400Rows04864_05120
theorem screenB592400Block04608_05120 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04608 screenB592400Boundary05120 screenB592400Rows04608_05120 :=
  screenB592400Block04608_04864.append screenB592400Block04864_05120

def screenB592400Rows04096_05120 : List CellEndpoint := screenB592400Rows04096_04608++screenB592400Rows04608_05120
theorem screenB592400Block04096_05120 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04096 screenB592400Boundary05120 screenB592400Rows04096_05120 :=
  screenB592400Block04096_04608.append screenB592400Block04608_05120

end V8.RealModel.ScreenGrid
