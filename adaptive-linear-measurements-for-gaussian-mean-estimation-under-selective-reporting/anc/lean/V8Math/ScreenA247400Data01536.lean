import V8Math.ScreenA247400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA247400Rows01536_01568 : List CellEndpoint := [
  ⟨4419066,4651211⟩,
  ⟨4418785,4650942⟩,
  ⟨4418504,4650674⟩,
  ⟨4418223,4650406⟩,
  ⟨4417942,4650138⟩,
  ⟨4417662,4649870⟩,
  ⟨4417382,4649603⟩,
  ⟨4417101,4649335⟩,
  ⟨4416821,4649068⟩,
  ⟨4416542,4648801⟩,
  ⟨4416262,4648534⟩,
  ⟨4415982,4648267⟩,
  ⟨4415703,4648001⟩,
  ⟨4415424,4647734⟩,
  ⟨4415145,4647468⟩,
  ⟨4414866,4647202⟩,
  ⟨4414587,4646936⟩,
  ⟨4414309,4646670⟩,
  ⟨4414030,4646404⟩,
  ⟨4413752,4646138⟩,
  ⟨4413474,4645873⟩,
  ⟨4413196,4645608⟩,
  ⟨4412919,4645343⟩,
  ⟨4412641,4645078⟩,
  ⟨4412364,4644813⟩,
  ⟨4412086,4644548⟩,
  ⟨4411809,4644284⟩,
  ⟨4411532,4644020⟩,
  ⟨4411256,4643756⟩,
  ⟨4410979,4643492⟩,
  ⟨4410703,4643228⟩,
  ⟨4410426,4642964⟩
]

theorem screenA247400Block01536_01568 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01536 screenA247400Boundary01568 screenA247400Rows01536_01568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 1536 screenA247400Rows01536_01568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows01568_01600 : List CellEndpoint := [
  ⟨4410150,4642701⟩,
  ⟨4409874,4642437⟩,
  ⟨4409598,4642174⟩,
  ⟨4409323,4641911⟩,
  ⟨4409047,4641648⟩,
  ⟨4408772,4641385⟩,
  ⟨4408497,4641123⟩,
  ⟨4408222,4640860⟩,
  ⟨4407947,4640598⟩,
  ⟨4407672,4640336⟩,
  ⟨4407398,4640074⟩,
  ⟨4407124,4639812⟩,
  ⟨4406849,4639550⟩,
  ⟨4406575,4639289⟩,
  ⟨4406301,4639027⟩,
  ⟨4406028,4638766⟩,
  ⟨4405754,4638505⟩,
  ⟨4405481,4638244⟩,
  ⟨4405207,4637983⟩,
  ⟨4404934,4637723⟩,
  ⟨4404661,4637462⟩,
  ⟨4404389,4637202⟩,
  ⟨4404116,4636942⟩,
  ⟨4403844,4636682⟩,
  ⟨4403571,4636422⟩,
  ⟨4403299,4636162⟩,
  ⟨4403027,4635903⟩,
  ⟨4402755,4635643⟩,
  ⟨4402483,4635384⟩,
  ⟨4402212,4635125⟩,
  ⟨4401941,4634866⟩,
  ⟨4401669,4634607⟩
]

theorem screenA247400Block01568_01600 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01568 screenA247400Boundary01600 screenA247400Rows01568_01600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 1568 screenA247400Rows01568_01600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows01600_01632 : List CellEndpoint := [
  ⟨4401398,4634348⟩,
  ⟨4401127,4634090⟩,
  ⟨4400857,4633831⟩,
  ⟨4400586,4633573⟩,
  ⟨4400315,4633315⟩,
  ⟨4400045,4633057⟩,
  ⟨4399775,4632799⟩,
  ⟨4399505,4632542⟩,
  ⟨4399235,4632284⟩,
  ⟨4398965,4632027⟩,
  ⟨4398696,4631769⟩,
  ⟨4398426,4631512⟩,
  ⟨4398157,4631256⟩,
  ⟨4397888,4630999⟩,
  ⟨4397619,4630742⟩,
  ⟨4397350,4630486⟩,
  ⟨4397082,4630229⟩,
  ⟨4396813,4629973⟩,
  ⟨4396545,4629717⟩,
  ⟨4396277,4629461⟩,
  ⟨4396009,4629205⟩,
  ⟨4395741,4628950⟩,
  ⟨4395473,4628694⟩,
  ⟨4395206,4628439⟩,
  ⟨4394938,4628184⟩,
  ⟨4394671,4627929⟩,
  ⟨4394404,4627674⟩,
  ⟨4394137,4627419⟩,
  ⟨4393870,4627165⟩,
  ⟨4393603,4626910⟩,
  ⟨4393337,4626656⟩,
  ⟨4393070,4626402⟩
]

theorem screenA247400Block01600_01632 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01600 screenA247400Boundary01632 screenA247400Rows01600_01632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 1600 screenA247400Rows01600_01632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows01632_01664 : List CellEndpoint := [
  ⟨4392804,4626148⟩,
  ⟨4392538,4625894⟩,
  ⟨4392272,4625640⟩,
  ⟨4392006,4625386⟩,
  ⟨4391741,4625133⟩,
  ⟨4391475,4624880⟩,
  ⟨4391210,4624627⟩,
  ⟨4390944,4624374⟩,
  ⟨4390679,4624121⟩,
  ⟨4390414,4623868⟩,
  ⟨4390150,4623615⟩,
  ⟨4389885,4623363⟩,
  ⟨4389621,4623111⟩,
  ⟨4389356,4622858⟩,
  ⟨4389092,4622606⟩,
  ⟨4388828,4622354⟩,
  ⟨4388564,4622103⟩,
  ⟨4388300,4621851⟩,
  ⟨4388037,4621600⟩,
  ⟨4387773,4621348⟩,
  ⟨4387510,4621097⟩,
  ⟨4387247,4620846⟩,
  ⟨4386984,4620595⟩,
  ⟨4386721,4620344⟩,
  ⟨4386458,4620094⟩,
  ⟨4386196,4619843⟩,
  ⟨4385933,4619593⟩,
  ⟨4385671,4619342⟩,
  ⟨4385409,4619092⟩,
  ⟨4385147,4618842⟩,
  ⟨4384885,4618593⟩,
  ⟨4384623,4618343⟩
]

theorem screenA247400Block01632_01664 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01632 screenA247400Boundary01664 screenA247400Rows01632_01664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 1632 screenA247400Rows01632_01664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows01664_01696 : List CellEndpoint := [
  ⟨4384362,4618093⟩,
  ⟨4384100,4617844⟩,
  ⟨4383839,4617595⟩,
  ⟨4383578,4617346⟩,
  ⟨4383317,4617097⟩,
  ⟨4383056,4616848⟩,
  ⟨4382795,4616599⟩,
  ⟨4382534,4616350⟩,
  ⟨4382274,4616102⟩,
  ⟨4382014,4615854⟩,
  ⟨4381754,4615606⟩,
  ⟨4381493,4615358⟩,
  ⟨4381234,4615110⟩,
  ⟨4380974,4614862⟩,
  ⟨4380714,4614614⟩,
  ⟨4380455,4614367⟩,
  ⟨4380195,4614119⟩,
  ⟨4379936,4613872⟩,
  ⟨4379677,4613625⟩,
  ⟨4379418,4613378⟩,
  ⟨4379160,4613131⟩,
  ⟨4378901,4612885⟩,
  ⟨4378643,4612638⟩,
  ⟨4378384,4612392⟩,
  ⟨4378126,4612145⟩,
  ⟨4377868,4611899⟩,
  ⟨4377610,4611653⟩,
  ⟨4377352,4611407⟩,
  ⟨4377095,4611162⟩,
  ⟨4376837,4610916⟩,
  ⟨4376580,4610670⟩,
  ⟨4376322,4610425⟩
]

theorem screenA247400Block01664_01696 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01664 screenA247400Boundary01696 screenA247400Rows01664_01696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 1664 screenA247400Rows01664_01696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows01696_01728 : List CellEndpoint := [
  ⟨4376065,4610180⟩,
  ⟨4375808,4609935⟩,
  ⟨4375552,4609690⟩,
  ⟨4375295,4609445⟩,
  ⟨4375038,4609200⟩,
  ⟨4374782,4608956⟩,
  ⟨4374526,4608711⟩,
  ⟨4374269,4608467⟩,
  ⟨4374013,4608223⟩,
  ⟨4373758,4607979⟩,
  ⟨4373502,4607735⟩,
  ⟨4373246,4607491⟩,
  ⟨4372991,4607248⟩,
  ⟨4372736,4607004⟩,
  ⟨4372480,4606761⟩,
  ⟨4372225,4606518⟩,
  ⟨4371970,4606274⟩,
  ⟨4371716,4606031⟩,
  ⟨4371461,4605789⟩,
  ⟨4371206,4605546⟩,
  ⟨4370952,4605303⟩,
  ⟨4370698,4605061⟩,
  ⟨4370444,4604818⟩,
  ⟨4370190,4604576⟩,
  ⟨4369936,4604334⟩,
  ⟨4369682,4604092⟩,
  ⟨4369429,4603850⟩,
  ⟨4369175,4603609⟩,
  ⟨4368922,4603367⟩,
  ⟨4368669,4603126⟩,
  ⟨4368416,4602884⟩,
  ⟨4368163,4602643⟩
]

theorem screenA247400Block01696_01728 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01696 screenA247400Boundary01728 screenA247400Rows01696_01728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 1696 screenA247400Rows01696_01728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows01728_01760 : List CellEndpoint := [
  ⟨4367910,4602402⟩,
  ⟨4367657,4602161⟩,
  ⟨4367405,4601920⟩,
  ⟨4367153,4601680⟩,
  ⟨4366900,4601439⟩,
  ⟨4366648,4601199⟩,
  ⟨4366396,4600959⟩,
  ⟨4366144,4600718⟩,
  ⟨4365893,4600478⟩,
  ⟨4365641,4600238⟩,
  ⟨4365390,4599999⟩,
  ⟨4365138,4599759⟩,
  ⟨4364887,4599520⟩,
  ⟨4364636,4599280⟩,
  ⟨4364385,4599041⟩,
  ⟨4364134,4598802⟩,
  ⟨4363884,4598563⟩,
  ⟨4363633,4598324⟩,
  ⟨4363383,4598085⟩,
  ⟨4363133,4597846⟩,
  ⟨4362882,4597608⟩,
  ⟨4362632,4597369⟩,
  ⟨4362382,4597131⟩,
  ⟨4362133,4596893⟩,
  ⟨4361883,4596655⟩,
  ⟨4361634,4596417⟩,
  ⟨4361384,4596179⟩,
  ⟨4361135,4595942⟩,
  ⟨4360886,4595704⟩,
  ⟨4360637,4595467⟩,
  ⟨4360388,4595229⟩,
  ⟨4360139,4594992⟩
]

theorem screenA247400Block01728_01760 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01728 screenA247400Boundary01760 screenA247400Rows01728_01760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 1728 screenA247400Rows01728_01760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows01760_01792 : List CellEndpoint := [
  ⟨4359891,4594755⟩,
  ⟨4359642,4594518⟩,
  ⟨4359394,4594282⟩,
  ⟨4359146,4594045⟩,
  ⟨4358898,4593808⟩,
  ⟨4358650,4593572⟩,
  ⟨4358402,4593336⟩,
  ⟨4358154,4593100⟩,
  ⟨4357907,4592864⟩,
  ⟨4357659,4592628⟩,
  ⟨4357412,4592392⟩,
  ⟨4357165,4592156⟩,
  ⟨4356918,4591921⟩,
  ⟨4356671,4591685⟩,
  ⟨4356424,4591450⟩,
  ⟨4356177,4591215⟩,
  ⟨4355931,4590980⟩,
  ⟨4355684,4590745⟩,
  ⟨4355438,4590510⟩,
  ⟨4355192,4590275⟩,
  ⟨4354946,4590040⟩,
  ⟨4354700,4589806⟩,
  ⟨4354454,4589572⟩,
  ⟨4354208,4589337⟩,
  ⟨4353963,4589103⟩,
  ⟨4353717,4588869⟩,
  ⟨4353472,4588635⟩,
  ⟨4353227,4588402⟩,
  ⟨4352982,4588168⟩,
  ⟨4352737,4587935⟩,
  ⟨4352492,4587701⟩,
  ⟨4352247,4587468⟩
]

theorem screenA247400Block01760_01792 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01760 screenA247400Boundary01792 screenA247400Rows01760_01792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 1760 screenA247400Rows01760_01792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows01792_01824 : List CellEndpoint := [
  ⟨4352003,4587235⟩,
  ⟨4351758,4587002⟩,
  ⟨4351514,4586769⟩,
  ⟨4351270,4586536⟩,
  ⟨4351026,4586303⟩,
  ⟨4350782,4586071⟩,
  ⟨4350538,4585838⟩,
  ⟨4350294,4585606⟩,
  ⟨4350051,4585374⟩,
  ⟨4349807,4585142⟩,
  ⟨4349564,4584910⟩,
  ⟨4349321,4584678⟩,
  ⟨4349078,4584446⟩,
  ⟨4348835,4584215⟩,
  ⟨4348592,4583983⟩,
  ⟨4348349,4583752⟩,
  ⟨4348107,4583521⟩,
  ⟨4347864,4583289⟩,
  ⟨4347622,4583058⟩,
  ⟨4347380,4582828⟩,
  ⟨4347137,4582597⟩,
  ⟨4346895,4582366⟩,
  ⟨4346654,4582136⟩,
  ⟨4346412,4581905⟩,
  ⟨4346170,4581675⟩,
  ⟨4345929,4581445⟩,
  ⟨4345687,4581214⟩,
  ⟨4345446,4580984⟩,
  ⟨4345205,4580755⟩,
  ⟨4344964,4580525⟩,
  ⟨4344723,4580295⟩,
  ⟨4344482,4580066⟩
]

theorem screenA247400Block01792_01824 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01792 screenA247400Boundary01824 screenA247400Rows01792_01824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 1792 screenA247400Rows01792_01824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows01824_01856 : List CellEndpoint := [
  ⟨4344242,4579836⟩,
  ⟨4344001,4579607⟩,
  ⟨4343761,4579378⟩,
  ⟨4343520,4579149⟩,
  ⟨4343280,4578920⟩,
  ⟨4343040,4578691⟩,
  ⟨4342800,4578462⟩,
  ⟨4342560,4578234⟩,
  ⟨4342321,4578005⟩,
  ⟨4342081,4577777⟩,
  ⟨4341841,4577549⟩,
  ⟨4341602,4577321⟩,
  ⟨4341363,4577093⟩,
  ⟨4341124,4576865⟩,
  ⟨4340885,4576637⟩,
  ⟨4340646,4576409⟩,
  ⟨4340407,4576182⟩,
  ⟨4340168,4575954⟩,
  ⟨4339930,4575727⟩,
  ⟨4339692,4575500⟩,
  ⟨4339453,4575272⟩,
  ⟨4339215,4575045⟩,
  ⟨4338977,4574819⟩,
  ⟨4338739,4574592⟩,
  ⟨4338501,4574365⟩,
  ⟨4338264,4574139⟩,
  ⟨4338026,4573912⟩,
  ⟨4337788,4573686⟩,
  ⟨4337551,4573460⟩,
  ⟨4337314,4573233⟩,
  ⟨4337077,4573007⟩,
  ⟨4336840,4572782⟩
]

theorem screenA247400Block01824_01856 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01824 screenA247400Boundary01856 screenA247400Rows01824_01856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 1824 screenA247400Rows01824_01856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows01856_01888 : List CellEndpoint := [
  ⟨4336603,4572556⟩,
  ⟨4336366,4572330⟩,
  ⟨4336129,4572105⟩,
  ⟨4335893,4571879⟩,
  ⟨4335656,4571654⟩,
  ⟨4335420,4571429⟩,
  ⟨4335184,4571204⟩,
  ⟨4334948,4570979⟩,
  ⟨4334712,4570754⟩,
  ⟨4334476,4570529⟩,
  ⟨4334240,4570304⟩,
  ⟨4334005,4570080⟩,
  ⟨4333769,4569855⟩,
  ⟨4333534,4569631⟩,
  ⟨4333298,4569407⟩,
  ⟨4333063,4569183⟩,
  ⟨4332828,4568959⟩,
  ⟨4332593,4568735⟩,
  ⟨4332358,4568511⟩,
  ⟨4332124,4568287⟩,
  ⟨4331889,4568064⟩,
  ⟨4331655,4567840⟩,
  ⟨4331420,4567617⟩,
  ⟨4331186,4567394⟩,
  ⟨4330952,4567170⟩,
  ⟨4330718,4566947⟩,
  ⟨4330484,4566725⟩,
  ⟨4330250,4566502⟩,
  ⟨4330016,4566279⟩,
  ⟨4329783,4566056⟩,
  ⟨4329549,4565834⟩,
  ⟨4329316,4565612⟩
]

theorem screenA247400Block01856_01888 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01856 screenA247400Boundary01888 screenA247400Rows01856_01888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 1856 screenA247400Rows01856_01888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows01888_01920 : List CellEndpoint := [
  ⟨4329083,4565389⟩,
  ⟨4328850,4565167⟩,
  ⟨4328617,4564945⟩,
  ⟨4328384,4564723⟩,
  ⟨4328151,4564501⟩,
  ⟨4327918,4564280⟩,
  ⟨4327686,4564058⟩,
  ⟨4327453,4563836⟩,
  ⟨4327221,4563615⟩,
  ⟨4326988,4563394⟩,
  ⟨4326756,4563173⟩,
  ⟨4326524,4562951⟩,
  ⟨4326292,4562731⟩,
  ⟨4326061,4562510⟩,
  ⟨4325829,4562289⟩,
  ⟨4325597,4562068⟩,
  ⟨4325366,4561848⟩,
  ⟨4325134,4561627⟩,
  ⟨4324903,4561407⟩,
  ⟨4324672,4561187⟩,
  ⟨4324441,4560966⟩,
  ⟨4324210,4560746⟩,
  ⟨4323979,4560527⟩,
  ⟨4323749,4560307⟩,
  ⟨4323518,4560087⟩,
  ⟨4323287,4559867⟩,
  ⟨4323057,4559648⟩,
  ⟨4322827,4559429⟩,
  ⟨4322597,4559209⟩,
  ⟨4322367,4558990⟩,
  ⟨4322137,4558771⟩,
  ⟨4321907,4558552⟩
]

theorem screenA247400Block01888_01920 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01888 screenA247400Boundary01920 screenA247400Rows01888_01920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 1888 screenA247400Rows01888_01920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows01920_01952 : List CellEndpoint := [
  ⟨4321677,4558333⟩,
  ⟨4321448,4558114⟩,
  ⟨4321218,4557896⟩,
  ⟨4320989,4557677⟩,
  ⟨4320759,4557459⟩,
  ⟨4320530,4557240⟩,
  ⟨4320301,4557022⟩,
  ⟨4320072,4556804⟩,
  ⟨4319843,4556586⟩,
  ⟨4319615,4556368⟩,
  ⟨4319386,4556150⟩,
  ⟨4319157,4555932⟩,
  ⟨4318929,4555715⟩,
  ⟨4318701,4555497⟩,
  ⟨4318472,4555280⟩,
  ⟨4318244,4555063⟩,
  ⟨4318016,4554845⟩,
  ⟨4317788,4554628⟩,
  ⟨4317561,4554411⟩,
  ⟨4317333,4554194⟩,
  ⟨4317105,4553977⟩,
  ⟨4316878,4553761⟩,
  ⟨4316650,4553544⟩,
  ⟨4316423,4553328⟩,
  ⟨4316196,4553111⟩,
  ⟨4315969,4552895⟩,
  ⟨4315742,4552679⟩,
  ⟨4315515,4552463⟩,
  ⟨4315289,4552247⟩,
  ⟨4315062,4552031⟩,
  ⟨4314835,4551815⟩,
  ⟨4314609,4551599⟩
]

theorem screenA247400Block01920_01952 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01920 screenA247400Boundary01952 screenA247400Rows01920_01952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 1920 screenA247400Rows01920_01952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows01952_01984 : List CellEndpoint := [
  ⟨4314383,4551384⟩,
  ⟨4314156,4551168⟩,
  ⟨4313930,4550953⟩,
  ⟨4313704,4550738⟩,
  ⟨4313478,4550522⟩,
  ⟨4313253,4550307⟩,
  ⟨4313027,4550092⟩,
  ⟨4312801,4549877⟩,
  ⟨4312576,4549663⟩,
  ⟨4312351,4549448⟩,
  ⟨4312125,4549233⟩,
  ⟨4311900,4549019⟩,
  ⟨4311675,4548805⟩,
  ⟨4311450,4548590⟩,
  ⟨4311225,4548376⟩,
  ⟨4311001,4548162⟩,
  ⟨4310776,4547948⟩,
  ⟨4310551,4547734⟩,
  ⟨4310327,4547520⟩,
  ⟨4310103,4547307⟩,
  ⟨4309878,4547093⟩,
  ⟨4309654,4546880⟩,
  ⟨4309430,4546666⟩,
  ⟨4309206,4546453⟩,
  ⟨4308983,4546240⟩,
  ⟨4308759,4546027⟩,
  ⟨4308535,4545814⟩,
  ⟨4308312,4545601⟩,
  ⟨4308088,4545388⟩,
  ⟨4307865,4545175⟩,
  ⟨4307642,4544963⟩,
  ⟨4307419,4544750⟩
]

theorem screenA247400Block01952_01984 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01952 screenA247400Boundary01984 screenA247400Rows01952_01984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 1952 screenA247400Rows01952_01984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows01984_02016 : List CellEndpoint := [
  ⟨4307196,4544538⟩,
  ⟨4306973,4544326⟩,
  ⟨4306750,4544113⟩,
  ⟨4306527,4543901⟩,
  ⟨4306305,4543689⟩,
  ⟨4306082,4543477⟩,
  ⟨4305860,4543266⟩,
  ⟨4305638,4543054⟩,
  ⟨4305415,4542842⟩,
  ⟨4305193,4542631⟩,
  ⟨4304971,4542419⟩,
  ⟨4304749,4542208⟩,
  ⟨4304528,4541997⟩,
  ⟨4304306,4541786⟩,
  ⟨4304084,4541574⟩,
  ⟨4303863,4541364⟩,
  ⟨4303642,4541153⟩,
  ⟨4303420,4540942⟩,
  ⟨4303199,4540731⟩,
  ⟨4302978,4540521⟩,
  ⟨4302757,4540310⟩,
  ⟨4302536,4540100⟩,
  ⟨4302315,4539890⟩,
  ⟨4302095,4539679⟩,
  ⟨4301874,4539469⟩,
  ⟨4301654,4539259⟩,
  ⟨4301433,4539050⟩,
  ⟨4301213,4538840⟩,
  ⟨4300993,4538630⟩,
  ⟨4300773,4538420⟩,
  ⟨4300553,4538211⟩,
  ⟨4300333,4538002⟩
]

theorem screenA247400Block01984_02016 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01984 screenA247400Boundary02016 screenA247400Rows01984_02016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 1984 screenA247400Rows01984_02016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows02016_02048 : List CellEndpoint := [
  ⟨4300113,4537792⟩,
  ⟨4299893,4537583⟩,
  ⟨4299674,4537374⟩,
  ⟨4299454,4537165⟩,
  ⟨4299235,4536956⟩,
  ⟨4299015,4536747⟩,
  ⟨4298796,4536538⟩,
  ⟨4298577,4536330⟩,
  ⟨4298358,4536121⟩,
  ⟨4298139,4535913⟩,
  ⟨4297920,4535704⟩,
  ⟨4297702,4535496⟩,
  ⟨4297483,4535288⟩,
  ⟨4297265,4535080⟩,
  ⟨4297046,4534872⟩,
  ⟨4296828,4534664⟩,
  ⟨4296610,4534456⟩,
  ⟨4296392,4534248⟩,
  ⟨4296174,4534041⟩,
  ⟨4295956,4533833⟩,
  ⟨4295738,4533626⟩,
  ⟨4295520,4533418⟩,
  ⟨4295302,4533211⟩,
  ⟨4295085,4533004⟩,
  ⟨4294867,4532797⟩,
  ⟨4294650,4532590⟩,
  ⟨4294433,4532383⟩,
  ⟨4294216,4532176⟩,
  ⟨4293999,4531970⟩,
  ⟨4293782,4531763⟩,
  ⟨4293565,4531556⟩,
  ⟨4293348,4531350⟩
]

theorem screenA247400Block02016_02048 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02016 screenA247400Boundary02048 screenA247400Rows02016_02048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 2016 screenA247400Rows02016_02048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows01536_01600 : List CellEndpoint := screenA247400Rows01536_01568++screenA247400Rows01568_01600
theorem screenA247400Block01536_01600 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01536 screenA247400Boundary01600 screenA247400Rows01536_01600 :=
  screenA247400Block01536_01568.append screenA247400Block01568_01600

def screenA247400Rows01600_01664 : List CellEndpoint := screenA247400Rows01600_01632++screenA247400Rows01632_01664
theorem screenA247400Block01600_01664 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01600 screenA247400Boundary01664 screenA247400Rows01600_01664 :=
  screenA247400Block01600_01632.append screenA247400Block01632_01664

def screenA247400Rows01536_01664 : List CellEndpoint := screenA247400Rows01536_01600++screenA247400Rows01600_01664
theorem screenA247400Block01536_01664 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01536 screenA247400Boundary01664 screenA247400Rows01536_01664 :=
  screenA247400Block01536_01600.append screenA247400Block01600_01664

def screenA247400Rows01664_01728 : List CellEndpoint := screenA247400Rows01664_01696++screenA247400Rows01696_01728
theorem screenA247400Block01664_01728 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01664 screenA247400Boundary01728 screenA247400Rows01664_01728 :=
  screenA247400Block01664_01696.append screenA247400Block01696_01728

def screenA247400Rows01728_01792 : List CellEndpoint := screenA247400Rows01728_01760++screenA247400Rows01760_01792
theorem screenA247400Block01728_01792 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01728 screenA247400Boundary01792 screenA247400Rows01728_01792 :=
  screenA247400Block01728_01760.append screenA247400Block01760_01792

def screenA247400Rows01664_01792 : List CellEndpoint := screenA247400Rows01664_01728++screenA247400Rows01728_01792
theorem screenA247400Block01664_01792 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01664 screenA247400Boundary01792 screenA247400Rows01664_01792 :=
  screenA247400Block01664_01728.append screenA247400Block01728_01792

def screenA247400Rows01536_01792 : List CellEndpoint := screenA247400Rows01536_01664++screenA247400Rows01664_01792
theorem screenA247400Block01536_01792 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01536 screenA247400Boundary01792 screenA247400Rows01536_01792 :=
  screenA247400Block01536_01664.append screenA247400Block01664_01792

def screenA247400Rows01792_01856 : List CellEndpoint := screenA247400Rows01792_01824++screenA247400Rows01824_01856
theorem screenA247400Block01792_01856 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01792 screenA247400Boundary01856 screenA247400Rows01792_01856 :=
  screenA247400Block01792_01824.append screenA247400Block01824_01856

def screenA247400Rows01856_01920 : List CellEndpoint := screenA247400Rows01856_01888++screenA247400Rows01888_01920
theorem screenA247400Block01856_01920 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01856 screenA247400Boundary01920 screenA247400Rows01856_01920 :=
  screenA247400Block01856_01888.append screenA247400Block01888_01920

def screenA247400Rows01792_01920 : List CellEndpoint := screenA247400Rows01792_01856++screenA247400Rows01856_01920
theorem screenA247400Block01792_01920 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01792 screenA247400Boundary01920 screenA247400Rows01792_01920 :=
  screenA247400Block01792_01856.append screenA247400Block01856_01920

def screenA247400Rows01920_01984 : List CellEndpoint := screenA247400Rows01920_01952++screenA247400Rows01952_01984
theorem screenA247400Block01920_01984 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01920 screenA247400Boundary01984 screenA247400Rows01920_01984 :=
  screenA247400Block01920_01952.append screenA247400Block01952_01984

def screenA247400Rows01984_02048 : List CellEndpoint := screenA247400Rows01984_02016++screenA247400Rows02016_02048
theorem screenA247400Block01984_02048 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01984 screenA247400Boundary02048 screenA247400Rows01984_02048 :=
  screenA247400Block01984_02016.append screenA247400Block02016_02048

def screenA247400Rows01920_02048 : List CellEndpoint := screenA247400Rows01920_01984++screenA247400Rows01984_02048
theorem screenA247400Block01920_02048 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01920 screenA247400Boundary02048 screenA247400Rows01920_02048 :=
  screenA247400Block01920_01984.append screenA247400Block01984_02048

def screenA247400Rows01792_02048 : List CellEndpoint := screenA247400Rows01792_01920++screenA247400Rows01920_02048
theorem screenA247400Block01792_02048 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01792 screenA247400Boundary02048 screenA247400Rows01792_02048 :=
  screenA247400Block01792_01920.append screenA247400Block01920_02048

def screenA247400Rows01536_02048 : List CellEndpoint := screenA247400Rows01536_01792++screenA247400Rows01792_02048
theorem screenA247400Block01536_02048 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01536 screenA247400Boundary02048 screenA247400Rows01536_02048 :=
  screenA247400Block01536_01792.append screenA247400Block01792_02048

end V8.RealModel.ScreenGrid
