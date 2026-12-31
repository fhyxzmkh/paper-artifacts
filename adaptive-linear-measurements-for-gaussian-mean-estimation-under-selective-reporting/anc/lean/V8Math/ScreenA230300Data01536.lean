import V8Math.ScreenA230300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA230300Rows01536_01568 : List CellEndpoint := [
  ⟨4401547,4634501⟩,
  ⟨4401265,4634231⟩,
  ⟨4400983,4633962⟩,
  ⟨4400701,4633693⟩,
  ⟨4400419,4633425⟩,
  ⟨4400138,4633156⟩,
  ⟨4399856,4632887⟩,
  ⟨4399575,4632619⟩,
  ⟨4399294,4632351⟩,
  ⟨4399013,4632083⟩,
  ⟨4398732,4631815⟩,
  ⟨4398452,4631547⟩,
  ⟨4398172,4631280⟩,
  ⟨4397891,4631012⟩,
  ⟨4397611,4630745⟩,
  ⟨4397331,4630478⟩,
  ⟨4397052,4630211⟩,
  ⟨4396772,4629944⟩,
  ⟨4396493,4629678⟩,
  ⟨4396214,4629411⟩,
  ⟨4395934,4629145⟩,
  ⟨4395656,4628879⟩,
  ⟨4395377,4628613⟩,
  ⟨4395098,4628347⟩,
  ⟨4394820,4628082⟩,
  ⟨4394542,4627816⟩,
  ⟨4394264,4627551⟩,
  ⟨4393986,4627286⟩,
  ⟨4393708,4627021⟩,
  ⟨4393430,4626756⟩,
  ⟨4393153,4626491⟩,
  ⟨4392876,4626226⟩
]

theorem screenA230300Block01536_01568 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01536 screenA230300Boundary01568 screenA230300Rows01536_01568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 1536 screenA230300Rows01536_01568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows01568_01600 : List CellEndpoint := [
  ⟨4392598,4625962⟩,
  ⟨4392321,4625698⟩,
  ⟨4392045,4625434⟩,
  ⟨4391768,4625170⟩,
  ⟨4391492,4624906⟩,
  ⟨4391215,4624642⟩,
  ⟨4390939,4624379⟩,
  ⟨4390663,4624116⟩,
  ⟨4390387,4623852⟩,
  ⟨4390112,4623589⟩,
  ⟨4389836,4623326⟩,
  ⟨4389561,4623064⟩,
  ⟨4389285,4622801⟩,
  ⟨4389010,4622539⟩,
  ⟨4388736,4622277⟩,
  ⟨4388461,4622014⟩,
  ⟨4388186,4621752⟩,
  ⟨4387912,4621491⟩,
  ⟨4387638,4621229⟩,
  ⟨4387363,4620968⟩,
  ⟨4387090,4620706⟩,
  ⟨4386816,4620445⟩,
  ⟨4386542,4620184⟩,
  ⟨4386269,4619923⟩,
  ⟨4385995,4619662⟩,
  ⟨4385722,4619402⟩,
  ⟨4385449,4619141⟩,
  ⟨4385176,4618881⟩,
  ⟨4384904,4618621⟩,
  ⟨4384631,4618361⟩,
  ⟨4384359,4618101⟩,
  ⟨4384086,4617841⟩
]

theorem screenA230300Block01568_01600 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01568 screenA230300Boundary01600 screenA230300Rows01568_01600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 1568 screenA230300Rows01568_01600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows01600_01632 : List CellEndpoint := [
  ⟨4383814,4617582⟩,
  ⟨4383542,4617322⟩,
  ⟨4383271,4617063⟩,
  ⟨4382999,4616804⟩,
  ⟨4382728,4616545⟩,
  ⟨4382456,4616286⟩,
  ⟨4382185,4616028⟩,
  ⟨4381914,4615769⟩,
  ⟨4381643,4615511⟩,
  ⟨4381373,4615252⟩,
  ⟨4381102,4614994⟩,
  ⟨4380832,4614736⟩,
  ⟨4380561,4614479⟩,
  ⟨4380291,4614221⟩,
  ⟨4380021,4613964⟩,
  ⟨4379752,4613706⟩,
  ⟨4379482,4613449⟩,
  ⟨4379213,4613192⟩,
  ⟨4378943,4612935⟩,
  ⟨4378674,4612678⟩,
  ⟨4378405,4612422⟩,
  ⟨4378136,4612165⟩,
  ⟨4377867,4611909⟩,
  ⟨4377599,4611653⟩,
  ⟨4377330,4611397⟩,
  ⟨4377062,4611141⟩,
  ⟨4376794,4610885⟩,
  ⟨4376526,4610630⟩,
  ⟨4376258,4610374⟩,
  ⟨4375991,4610119⟩,
  ⟨4375723,4609864⟩,
  ⟨4375456,4609609⟩
]

theorem screenA230300Block01600_01632 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01600 screenA230300Boundary01632 screenA230300Rows01600_01632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 1600 screenA230300Rows01600_01632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows01632_01664 : List CellEndpoint := [
  ⟨4375188,4609354⟩,
  ⟨4374921,4609099⟩,
  ⟨4374654,4608844⟩,
  ⟨4374388,4608590⟩,
  ⟨4374121,4608336⟩,
  ⟨4373855,4608081⟩,
  ⟨4373588,4607827⟩,
  ⟨4373322,4607574⟩,
  ⟨4373056,4607320⟩,
  ⟨4372790,4607066⟩,
  ⟨4372524,4606813⟩,
  ⟨4372259,4606559⟩,
  ⟨4371993,4606306⟩,
  ⟨4371728,4606053⟩,
  ⟨4371463,4605800⟩,
  ⟨4371198,4605548⟩,
  ⟨4370933,4605295⟩,
  ⟨4370668,4605043⟩,
  ⟨4370404,4604790⟩,
  ⟨4370139,4604538⟩,
  ⟨4369875,4604286⟩,
  ⟨4369611,4604034⟩,
  ⟨4369347,4603782⟩,
  ⟨4369083,4603531⟩,
  ⟨4368819,4603279⟩,
  ⟨4368556,4603028⟩,
  ⟨4368292,4602777⟩,
  ⟨4368029,4602526⟩,
  ⟨4367766,4602275⟩,
  ⟨4367503,4602024⟩,
  ⟨4367240,4601773⟩,
  ⟨4366977,4601523⟩
]

theorem screenA230300Block01632_01664 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01632 screenA230300Boundary01664 screenA230300Rows01632_01664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 1632 screenA230300Rows01632_01664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows01664_01696 : List CellEndpoint := [
  ⟨4366715,4601272⟩,
  ⟨4366452,4601022⟩,
  ⟨4366190,4600772⟩,
  ⟨4365928,4600522⟩,
  ⟨4365666,4600272⟩,
  ⟨4365404,4600022⟩,
  ⟨4365143,4599773⟩,
  ⟨4364881,4599523⟩,
  ⟨4364620,4599274⟩,
  ⟨4364358,4599025⟩,
  ⟨4364097,4598776⟩,
  ⟨4363836,4598527⟩,
  ⟨4363575,4598278⟩,
  ⟨4363315,4598030⟩,
  ⟨4363054,4597781⟩,
  ⟨4362794,4597533⟩,
  ⟨4362533,4597285⟩,
  ⟨4362273,4597037⟩,
  ⟨4362013,4596789⟩,
  ⟨4361753,4596541⟩,
  ⟨4361494,4596293⟩,
  ⟨4361234,4596046⟩,
  ⟨4360975,4595799⟩,
  ⟨4360715,4595551⟩,
  ⟨4360456,4595304⟩,
  ⟨4360197,4595057⟩,
  ⟨4359938,4594810⟩,
  ⟨4359680,4594564⟩,
  ⟨4359421,4594317⟩,
  ⟨4359162,4594071⟩,
  ⟨4358904,4593824⟩,
  ⟨4358646,4593578⟩
]

theorem screenA230300Block01664_01696 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01664 screenA230300Boundary01696 screenA230300Rows01664_01696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 1664 screenA230300Rows01664_01696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows01696_01728 : List CellEndpoint := [
  ⟨4358388,4593332⟩,
  ⟨4358130,4593086⟩,
  ⟨4357872,4592840⟩,
  ⟨4357615,4592595⟩,
  ⟨4357357,4592349⟩,
  ⟨4357100,4592104⟩,
  ⟨4356842,4591859⟩,
  ⟨4356585,4591613⟩,
  ⟨4356328,4591368⟩,
  ⟨4356072,4591124⟩,
  ⟨4355815,4590879⟩,
  ⟨4355558,4590634⟩,
  ⟨4355302,4590390⟩,
  ⟨4355046,4590146⟩,
  ⟨4354790,4589901⟩,
  ⟨4354534,4589657⟩,
  ⟨4354278,4589413⟩,
  ⟨4354022,4589170⟩,
  ⟨4353766,4588926⟩,
  ⟨4353511,4588682⟩,
  ⟨4353256,4588439⟩,
  ⟨4353000,4588196⟩,
  ⟨4352745,4587952⟩,
  ⟨4352490,4587709⟩,
  ⟨4352236,4587467⟩,
  ⟨4351981,4587224⟩,
  ⟨4351727,4586981⟩,
  ⟨4351472,4586739⟩,
  ⟨4351218,4586496⟩,
  ⟨4350964,4586254⟩,
  ⟨4350710,4586012⟩,
  ⟨4350456,4585770⟩
]

theorem screenA230300Block01696_01728 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01696 screenA230300Boundary01728 screenA230300Rows01696_01728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 1696 screenA230300Rows01696_01728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows01728_01760 : List CellEndpoint := [
  ⟨4350202,4585528⟩,
  ⟨4349949,4585286⟩,
  ⟨4349695,4585045⟩,
  ⟨4349442,4584803⟩,
  ⟨4349189,4584562⟩,
  ⟨4348936,4584321⟩,
  ⟨4348683,4584079⟩,
  ⟨4348430,4583838⟩,
  ⟨4348177,4583598⟩,
  ⟨4347925,4583357⟩,
  ⟨4347672,4583116⟩,
  ⟨4347420,4582876⟩,
  ⟨4347168,4582636⟩,
  ⟨4346916,4582395⟩,
  ⟨4346664,4582155⟩,
  ⟨4346413,4581915⟩,
  ⟨4346161,4581675⟩,
  ⟨4345909,4581436⟩,
  ⟨4345658,4581196⟩,
  ⟨4345407,4580957⟩,
  ⟨4345156,4580717⟩,
  ⟨4344905,4580478⟩,
  ⟨4344654,4580239⟩,
  ⟨4344403,4580000⟩,
  ⟨4344153,4579761⟩,
  ⟨4343902,4579523⟩,
  ⟨4343652,4579284⟩,
  ⟨4343402,4579046⟩,
  ⟨4343152,4578807⟩,
  ⟨4342902,4578569⟩,
  ⟨4342652,4578331⟩,
  ⟨4342403,4578093⟩
]

theorem screenA230300Block01728_01760 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01728 screenA230300Boundary01760 screenA230300Rows01728_01760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 1728 screenA230300Rows01728_01760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows01760_01792 : List CellEndpoint := [
  ⟨4342153,4577855⟩,
  ⟨4341904,4577617⟩,
  ⟨4341654,4577380⟩,
  ⟨4341405,4577142⟩,
  ⟨4341156,4576905⟩,
  ⟨4340907,4576668⟩,
  ⟨4340659,4576431⟩,
  ⟨4340410,4576194⟩,
  ⟨4340162,4575957⟩,
  ⟨4339913,4575720⟩,
  ⟨4339665,4575484⟩,
  ⟨4339417,4575247⟩,
  ⟨4339169,4575011⟩,
  ⟨4338921,4574774⟩,
  ⟨4338673,4574538⟩,
  ⟨4338426,4574302⟩,
  ⟨4338178,4574067⟩,
  ⟨4337931,4573831⟩,
  ⟨4337684,4573595⟩,
  ⟨4337436,4573360⟩,
  ⟨4337190,4573124⟩,
  ⟨4336943,4572889⟩,
  ⟨4336696,4572654⟩,
  ⟨4336449,4572419⟩,
  ⟨4336203,4572184⟩,
  ⟨4335957,4571949⟩,
  ⟨4335710,4571714⟩,
  ⟨4335464,4571480⟩,
  ⟨4335218,4571245⟩,
  ⟨4334972,4571011⟩,
  ⟨4334727,4570777⟩,
  ⟨4334481,4570543⟩
]

theorem screenA230300Block01760_01792 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01760 screenA230300Boundary01792 screenA230300Rows01760_01792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 1760 screenA230300Rows01760_01792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows01792_01824 : List CellEndpoint := [
  ⟨4334236,4570309⟩,
  ⟨4333990,4570075⟩,
  ⟨4333745,4569841⟩,
  ⟨4333500,4569608⟩,
  ⟨4333255,4569374⟩,
  ⟨4333010,4569141⟩,
  ⟨4332765,4568908⟩,
  ⟨4332521,4568675⟩,
  ⟨4332276,4568442⟩,
  ⟨4332032,4568209⟩,
  ⟨4331788,4567976⟩,
  ⟨4331544,4567744⟩,
  ⟨4331300,4567511⟩,
  ⟨4331056,4567279⟩,
  ⟨4330812,4567046⟩,
  ⟨4330568,4566814⟩,
  ⟨4330325,4566582⟩,
  ⟨4330081,4566350⟩,
  ⟨4329838,4566118⟩,
  ⟨4329595,4565887⟩,
  ⟨4329352,4565655⟩,
  ⟨4329109,4565424⟩,
  ⟨4328866,4565192⟩,
  ⟨4328624,4564961⟩,
  ⟨4328381,4564730⟩,
  ⟨4328139,4564499⟩,
  ⟨4327896,4564268⟩,
  ⟨4327654,4564037⟩,
  ⟨4327412,4563807⟩,
  ⟨4327170,4563576⟩,
  ⟨4326928,4563346⟩,
  ⟨4326687,4563115⟩
]

theorem screenA230300Block01792_01824 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01792 screenA230300Boundary01824 screenA230300Rows01792_01824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 1792 screenA230300Rows01792_01824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows01824_01856 : List CellEndpoint := [
  ⟨4326445,4562885⟩,
  ⟨4326204,4562655⟩,
  ⟨4325962,4562425⟩,
  ⟨4325721,4562195⟩,
  ⟨4325480,4561966⟩,
  ⟨4325239,4561736⟩,
  ⟨4324998,4561507⟩,
  ⟨4324758,4561277⟩,
  ⟨4324517,4561048⟩,
  ⟨4324276,4560819⟩,
  ⟨4324036,4560590⟩,
  ⟨4323796,4560361⟩,
  ⟨4323556,4560132⟩,
  ⟨4323316,4559903⟩,
  ⟨4323076,4559675⟩,
  ⟨4322836,4559446⟩,
  ⟨4322596,4559218⟩,
  ⟨4322357,4558990⟩,
  ⟨4322117,4558762⟩,
  ⟨4321878,4558534⟩,
  ⟨4321639,4558306⟩,
  ⟨4321400,4558078⟩,
  ⟨4321161,4557850⟩,
  ⟨4320922,4557623⟩,
  ⟨4320683,4557395⟩,
  ⟨4320445,4557168⟩,
  ⟨4320206,4556941⟩,
  ⟨4319968,4556714⟩,
  ⟨4319730,4556487⟩,
  ⟨4319491,4556260⟩,
  ⟨4319253,4556033⟩,
  ⟨4319016,4555806⟩
]

theorem screenA230300Block01824_01856 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01824 screenA230300Boundary01856 screenA230300Rows01824_01856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 1824 screenA230300Rows01824_01856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows01856_01888 : List CellEndpoint := [
  ⟨4318778,4555580⟩,
  ⟨4318540,4555353⟩,
  ⟨4318303,4555127⟩,
  ⟨4318065,4554901⟩,
  ⟨4317828,4554675⟩,
  ⟨4317591,4554449⟩,
  ⟨4317353,4554223⟩,
  ⟨4317116,4553997⟩,
  ⟨4316880,4553771⟩,
  ⟨4316643,4553546⟩,
  ⟨4316406,4553320⟩,
  ⟨4316170,4553095⟩,
  ⟨4315933,4552870⟩,
  ⟨4315697,4552645⟩,
  ⟨4315461,4552420⟩,
  ⟨4315225,4552195⟩,
  ⟨4314989,4551970⟩,
  ⟨4314753,4551745⟩,
  ⟨4314517,4551521⟩,
  ⟨4314282,4551296⟩,
  ⟨4314046,4551072⟩,
  ⟨4313811,4550848⟩,
  ⟨4313576,4550624⟩,
  ⟨4313340,4550400⟩,
  ⟨4313105,4550176⟩,
  ⟨4312870,4549952⟩,
  ⟨4312636,4549728⟩,
  ⟨4312401,4549505⟩,
  ⟨4312166,4549281⟩,
  ⟨4311932,4549058⟩,
  ⟨4311698,4548835⟩,
  ⟨4311463,4548612⟩
]

theorem screenA230300Block01856_01888 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01856 screenA230300Boundary01888 screenA230300Rows01856_01888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 1856 screenA230300Rows01856_01888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows01888_01920 : List CellEndpoint := [
  ⟨4311229,4548389⟩,
  ⟨4310995,4548166⟩,
  ⟨4310761,4547943⟩,
  ⟨4310527,4547720⟩,
  ⟨4310294,4547498⟩,
  ⟨4310060,4547275⟩,
  ⟨4309827,4547053⟩,
  ⟨4309593,4546830⟩,
  ⟨4309360,4546608⟩,
  ⟨4309127,4546386⟩,
  ⟨4308894,4546164⟩,
  ⟨4308661,4545942⟩,
  ⟨4308428,4545721⟩,
  ⟨4308196,4545499⟩,
  ⟨4307963,4545277⟩,
  ⟨4307731,4545056⟩,
  ⟨4307498,4544835⟩,
  ⟨4307266,4544614⟩,
  ⟨4307034,4544392⟩,
  ⟨4306802,4544171⟩,
  ⟨4306570,4543951⟩,
  ⟨4306338,4543730⟩,
  ⟨4306106,4543509⟩,
  ⟨4305875,4543289⟩,
  ⟨4305643,4543068⟩,
  ⟨4305412,4542848⟩,
  ⟨4305181,4542627⟩,
  ⟨4304950,4542407⟩,
  ⟨4304719,4542187⟩,
  ⟨4304488,4541967⟩,
  ⟨4304257,4541747⟩,
  ⟨4304026,4541528⟩
]

theorem screenA230300Block01888_01920 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01888 screenA230300Boundary01920 screenA230300Rows01888_01920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 1888 screenA230300Rows01888_01920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows01920_01952 : List CellEndpoint := [
  ⟨4303796,4541308⟩,
  ⟨4303565,4541089⟩,
  ⟨4303335,4540869⟩,
  ⟨4303104,4540650⟩,
  ⟨4302874,4540431⟩,
  ⟨4302644,4540212⟩,
  ⟨4302414,4539993⟩,
  ⟨4302184,4539774⟩,
  ⟨4301955,4539555⟩,
  ⟨4301725,4539336⟩,
  ⟨4301496,4539118⟩,
  ⟨4301266,4538899⟩,
  ⟨4301037,4538681⟩,
  ⟨4300808,4538462⟩,
  ⟨4300579,4538244⟩,
  ⟨4300350,4538026⟩,
  ⟨4300121,4537808⟩,
  ⟨4299892,4537590⟩,
  ⟨4299663,4537373⟩,
  ⟨4299435,4537155⟩,
  ⟨4299206,4536937⟩,
  ⟨4298978,4536720⟩,
  ⟨4298750,4536503⟩,
  ⟨4298522,4536285⟩,
  ⟨4298294,4536068⟩,
  ⟨4298066,4535851⟩,
  ⟨4297838,4535634⟩,
  ⟨4297610,4535417⟩,
  ⟨4297383,4535201⟩,
  ⟨4297155,4534984⟩,
  ⟨4296928,4534767⟩,
  ⟨4296701,4534551⟩
]

theorem screenA230300Block01920_01952 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01920 screenA230300Boundary01952 screenA230300Rows01920_01952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 1920 screenA230300Rows01920_01952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows01952_01984 : List CellEndpoint := [
  ⟨4296473,4534335⟩,
  ⟨4296246,4534119⟩,
  ⟨4296019,4533902⟩,
  ⟨4295792,4533686⟩,
  ⟨4295566,4533470⟩,
  ⟨4295339,4533255⟩,
  ⟨4295113,4533039⟩,
  ⟨4294886,4532823⟩,
  ⟨4294660,4532608⟩,
  ⟨4294434,4532392⟩,
  ⟨4294207,4532177⟩,
  ⟨4293981,4531962⟩,
  ⟨4293755,4531747⟩,
  ⟨4293530,4531532⟩,
  ⟨4293304,4531317⟩,
  ⟨4293078,4531102⟩,
  ⟨4292853,4530887⟩,
  ⟨4292627,4530673⟩,
  ⟨4292402,4530458⟩,
  ⟨4292177,4530244⟩,
  ⟨4291952,4530029⟩,
  ⟨4291727,4529815⟩,
  ⟨4291502,4529601⟩,
  ⟨4291277,4529387⟩,
  ⟨4291053,4529173⟩,
  ⟨4290828,4528959⟩,
  ⟨4290604,4528745⟩,
  ⟨4290379,4528532⟩,
  ⟨4290155,4528318⟩,
  ⟨4289931,4528105⟩,
  ⟨4289707,4527891⟩,
  ⟨4289483,4527678⟩
]

theorem screenA230300Block01952_01984 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01952 screenA230300Boundary01984 screenA230300Rows01952_01984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 1952 screenA230300Rows01952_01984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows01984_02016 : List CellEndpoint := [
  ⟨4289259,4527465⟩,
  ⟨4289035,4527252⟩,
  ⟨4288812,4527039⟩,
  ⟨4288588,4526826⟩,
  ⟨4288365,4526614⟩,
  ⟨4288141,4526401⟩,
  ⟨4287918,4526188⟩,
  ⟨4287695,4525976⟩,
  ⟨4287472,4525764⟩,
  ⟨4287249,4525551⟩,
  ⟨4287026,4525339⟩,
  ⟨4286803,4525127⟩,
  ⟨4286581,4524915⟩,
  ⟨4286358,4524703⟩,
  ⟨4286136,4524491⟩,
  ⟨4285913,4524280⟩,
  ⟨4285691,4524068⟩,
  ⟨4285469,4523857⟩,
  ⟨4285247,4523645⟩,
  ⟨4285025,4523434⟩,
  ⟨4284803,4523223⟩,
  ⟨4284582,4523012⟩,
  ⟨4284360,4522801⟩,
  ⟨4284138,4522590⟩,
  ⟨4283917,4522379⟩,
  ⟨4283696,4522168⟩,
  ⟨4283474,4521958⟩,
  ⟨4283253,4521747⟩,
  ⟨4283032,4521537⟩,
  ⟨4282811,4521326⟩,
  ⟨4282591,4521116⟩,
  ⟨4282370,4520906⟩
]

theorem screenA230300Block01984_02016 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01984 screenA230300Boundary02016 screenA230300Rows01984_02016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 1984 screenA230300Rows01984_02016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows02016_02048 : List CellEndpoint := [
  ⟨4282149,4520696⟩,
  ⟨4281929,4520486⟩,
  ⟨4281708,4520276⟩,
  ⟨4281488,4520066⟩,
  ⟨4281268,4519857⟩,
  ⟨4281047,4519647⟩,
  ⟨4280827,4519438⟩,
  ⟨4280608,4519228⟩,
  ⟨4280388,4519019⟩,
  ⟨4280168,4518810⟩,
  ⟨4279948,4518601⟩,
  ⟨4279729,4518392⟩,
  ⟨4279509,4518183⟩,
  ⟨4279290,4517974⟩,
  ⟨4279071,4517765⟩,
  ⟨4278852,4517557⟩,
  ⟨4278632,4517348⟩,
  ⟨4278414,4517140⟩,
  ⟨4278195,4516931⟩,
  ⟨4277976,4516723⟩,
  ⟨4277757,4516515⟩,
  ⟨4277539,4516307⟩,
  ⟨4277320,4516099⟩,
  ⟨4277102,4515891⟩,
  ⟨4276884,4515683⟩,
  ⟨4276665,4515476⟩,
  ⟨4276447,4515268⟩,
  ⟨4276229,4515061⟩,
  ⟨4276011,4514853⟩,
  ⟨4275794,4514646⟩,
  ⟨4275576,4514439⟩,
  ⟨4275358,4514231⟩
]

theorem screenA230300Block02016_02048 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02016 screenA230300Boundary02048 screenA230300Rows02016_02048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 2016 screenA230300Rows02016_02048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows01536_01600 : List CellEndpoint := screenA230300Rows01536_01568++screenA230300Rows01568_01600
theorem screenA230300Block01536_01600 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01536 screenA230300Boundary01600 screenA230300Rows01536_01600 :=
  screenA230300Block01536_01568.append screenA230300Block01568_01600

def screenA230300Rows01600_01664 : List CellEndpoint := screenA230300Rows01600_01632++screenA230300Rows01632_01664
theorem screenA230300Block01600_01664 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01600 screenA230300Boundary01664 screenA230300Rows01600_01664 :=
  screenA230300Block01600_01632.append screenA230300Block01632_01664

def screenA230300Rows01536_01664 : List CellEndpoint := screenA230300Rows01536_01600++screenA230300Rows01600_01664
theorem screenA230300Block01536_01664 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01536 screenA230300Boundary01664 screenA230300Rows01536_01664 :=
  screenA230300Block01536_01600.append screenA230300Block01600_01664

def screenA230300Rows01664_01728 : List CellEndpoint := screenA230300Rows01664_01696++screenA230300Rows01696_01728
theorem screenA230300Block01664_01728 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01664 screenA230300Boundary01728 screenA230300Rows01664_01728 :=
  screenA230300Block01664_01696.append screenA230300Block01696_01728

def screenA230300Rows01728_01792 : List CellEndpoint := screenA230300Rows01728_01760++screenA230300Rows01760_01792
theorem screenA230300Block01728_01792 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01728 screenA230300Boundary01792 screenA230300Rows01728_01792 :=
  screenA230300Block01728_01760.append screenA230300Block01760_01792

def screenA230300Rows01664_01792 : List CellEndpoint := screenA230300Rows01664_01728++screenA230300Rows01728_01792
theorem screenA230300Block01664_01792 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01664 screenA230300Boundary01792 screenA230300Rows01664_01792 :=
  screenA230300Block01664_01728.append screenA230300Block01728_01792

def screenA230300Rows01536_01792 : List CellEndpoint := screenA230300Rows01536_01664++screenA230300Rows01664_01792
theorem screenA230300Block01536_01792 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01536 screenA230300Boundary01792 screenA230300Rows01536_01792 :=
  screenA230300Block01536_01664.append screenA230300Block01664_01792

def screenA230300Rows01792_01856 : List CellEndpoint := screenA230300Rows01792_01824++screenA230300Rows01824_01856
theorem screenA230300Block01792_01856 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01792 screenA230300Boundary01856 screenA230300Rows01792_01856 :=
  screenA230300Block01792_01824.append screenA230300Block01824_01856

def screenA230300Rows01856_01920 : List CellEndpoint := screenA230300Rows01856_01888++screenA230300Rows01888_01920
theorem screenA230300Block01856_01920 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01856 screenA230300Boundary01920 screenA230300Rows01856_01920 :=
  screenA230300Block01856_01888.append screenA230300Block01888_01920

def screenA230300Rows01792_01920 : List CellEndpoint := screenA230300Rows01792_01856++screenA230300Rows01856_01920
theorem screenA230300Block01792_01920 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01792 screenA230300Boundary01920 screenA230300Rows01792_01920 :=
  screenA230300Block01792_01856.append screenA230300Block01856_01920

def screenA230300Rows01920_01984 : List CellEndpoint := screenA230300Rows01920_01952++screenA230300Rows01952_01984
theorem screenA230300Block01920_01984 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01920 screenA230300Boundary01984 screenA230300Rows01920_01984 :=
  screenA230300Block01920_01952.append screenA230300Block01952_01984

def screenA230300Rows01984_02048 : List CellEndpoint := screenA230300Rows01984_02016++screenA230300Rows02016_02048
theorem screenA230300Block01984_02048 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01984 screenA230300Boundary02048 screenA230300Rows01984_02048 :=
  screenA230300Block01984_02016.append screenA230300Block02016_02048

def screenA230300Rows01920_02048 : List CellEndpoint := screenA230300Rows01920_01984++screenA230300Rows01984_02048
theorem screenA230300Block01920_02048 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01920 screenA230300Boundary02048 screenA230300Rows01920_02048 :=
  screenA230300Block01920_01984.append screenA230300Block01984_02048

def screenA230300Rows01792_02048 : List CellEndpoint := screenA230300Rows01792_01920++screenA230300Rows01920_02048
theorem screenA230300Block01792_02048 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01792 screenA230300Boundary02048 screenA230300Rows01792_02048 :=
  screenA230300Block01792_01920.append screenA230300Block01920_02048

def screenA230300Rows01536_02048 : List CellEndpoint := screenA230300Rows01536_01792++screenA230300Rows01792_02048
theorem screenA230300Block01536_02048 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01536 screenA230300Boundary02048 screenA230300Rows01536_02048 :=
  screenA230300Block01536_01792.append screenA230300Block01792_02048

end V8.RealModel.ScreenGrid
