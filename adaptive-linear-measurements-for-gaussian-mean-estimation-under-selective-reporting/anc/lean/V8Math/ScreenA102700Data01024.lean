import V8Math.ScreenA102700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA102700Rows01024_01056 : List CellEndpoint := [
  ⟨4392694,4626194⟩,
  ⟨4392270,4625789⟩,
  ⟨4391847,4625385⟩,
  ⟨4391424,4624981⟩,
  ⟨4391001,4624578⟩,
  ⟨4390579,4624175⟩,
  ⟨4390157,4623772⟩,
  ⟨4389735,4623370⟩,
  ⟨4389314,4622968⟩,
  ⟨4388893,4622566⟩,
  ⟨4388472,4622165⟩,
  ⟨4388052,4621764⟩,
  ⟨4387633,4621363⟩,
  ⟨4387213,4620963⟩,
  ⟨4386794,4620563⟩,
  ⟨4386375,4620163⟩,
  ⟨4385957,4619764⟩,
  ⟨4385539,4619365⟩,
  ⟨4385122,4618967⟩,
  ⟨4384704,4618569⟩,
  ⟨4384287,4618171⟩,
  ⟨4383871,4617773⟩,
  ⟨4383455,4617376⟩,
  ⟨4383039,4616980⟩,
  ⟨4382624,4616583⟩,
  ⟨4382209,4616187⟩,
  ⟨4381794,4615791⟩,
  ⟨4381380,4615396⟩,
  ⟨4380966,4615001⟩,
  ⟨4380552,4614606⟩,
  ⟨4380139,4614212⟩,
  ⟨4379726,4613818⟩
]

theorem screenA102700Block01024_01056 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01024 screenA102700Boundary01056 screenA102700Rows01024_01056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 1024 screenA102700Rows01024_01056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows01056_01088 : List CellEndpoint := [
  ⟨4379313,4613424⟩,
  ⟨4378901,4613031⟩,
  ⟨4378489,4612638⟩,
  ⟨4378078,4612246⟩,
  ⟨4377667,4611853⟩,
  ⟨4377256,4611461⟩,
  ⟨4376845,4611070⟩,
  ⟨4376435,4610678⟩,
  ⟨4376026,4610287⟩,
  ⟨4375616,4609897⟩,
  ⟨4375207,4609507⟩,
  ⟨4374798,4609117⟩,
  ⟨4374390,4608727⟩,
  ⟨4373982,4608338⟩,
  ⟨4373574,4607949⟩,
  ⟨4373167,4607560⟩,
  ⟨4372760,4607172⟩,
  ⟨4372354,4606784⟩,
  ⟨4371947,4606397⟩,
  ⟨4371541,4606009⟩,
  ⟨4371136,4605622⟩,
  ⟨4370731,4605236⟩,
  ⟨4370326,4604850⟩,
  ⟨4369921,4604464⟩,
  ⟨4369517,4604078⟩,
  ⟨4369113,4603693⟩,
  ⟨4368709,4603308⟩,
  ⟨4368306,4602923⟩,
  ⟨4367903,4602539⟩,
  ⟨4367501,4602155⟩,
  ⟨4367099,4601771⟩,
  ⟨4366697,4601388⟩
]

theorem screenA102700Block01056_01088 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01056 screenA102700Boundary01088 screenA102700Rows01056_01088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 1056 screenA102700Rows01056_01088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows01088_01120 : List CellEndpoint := [
  ⟨4366295,4601005⟩,
  ⟨4365894,4600622⟩,
  ⟨4365493,4600240⟩,
  ⟨4365093,4599858⟩,
  ⟨4364693,4599476⟩,
  ⟨4364293,4599095⟩,
  ⟨4363893,4598714⟩,
  ⟨4363494,4598333⟩,
  ⟨4363095,4597952⟩,
  ⟨4362697,4597572⟩,
  ⟨4362298,4597192⟩,
  ⟨4361901,4596813⟩,
  ⟨4361503,4596434⟩,
  ⟨4361106,4596055⟩,
  ⟨4360709,4595676⟩,
  ⟨4360312,4595298⟩,
  ⟨4359916,4594920⟩,
  ⟨4359520,4594543⟩,
  ⟨4359125,4594165⟩,
  ⟨4358729,4593788⟩,
  ⟨4358335,4593412⟩,
  ⟨4357940,4593035⟩,
  ⟨4357546,4592659⟩,
  ⟨4357152,4592284⟩,
  ⟨4356758,4591908⟩,
  ⟨4356365,4591533⟩,
  ⟨4355972,4591158⟩,
  ⟨4355579,4590784⟩,
  ⟨4355187,4590410⟩,
  ⟨4354795,4590036⟩,
  ⟨4354403,4589662⟩,
  ⟨4354011,4589289⟩
]

theorem screenA102700Block01088_01120 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01088 screenA102700Boundary01120 screenA102700Rows01088_01120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 1088 screenA102700Rows01088_01120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows01120_01152 : List CellEndpoint := [
  ⟨4353620,4588916⟩,
  ⟨4353230,4588543⟩,
  ⟨4352839,4588171⟩,
  ⟨4352449,4587799⟩,
  ⟨4352059,4587427⟩,
  ⟨4351670,4587056⟩,
  ⟨4351281,4586684⟩,
  ⟨4350892,4586314⟩,
  ⟨4350503,4585943⟩,
  ⟨4350115,4585573⟩,
  ⟨4349727,4585203⟩,
  ⟨4349339,4584833⟩,
  ⟨4348952,4584464⟩,
  ⟨4348565,4584095⟩,
  ⟨4348178,4583726⟩,
  ⟨4347792,4583358⟩,
  ⟨4347406,4582989⟩,
  ⟨4347020,4582622⟩,
  ⟨4346634,4582254⟩,
  ⟨4346249,4581887⟩,
  ⟨4345864,4581520⟩,
  ⟨4345480,4581153⟩,
  ⟨4345096,4580787⟩,
  ⟨4344712,4580421⟩,
  ⟨4344328,4580055⟩,
  ⟨4343945,4579689⟩,
  ⟨4343562,4579324⟩,
  ⟨4343179,4578959⟩,
  ⟨4342796,4578595⟩,
  ⟨4342414,4578230⟩,
  ⟨4342033,4577866⟩,
  ⟨4341651,4577503⟩
]

theorem screenA102700Block01120_01152 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01120 screenA102700Boundary01152 screenA102700Rows01120_01152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 1120 screenA102700Rows01120_01152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows01152_01184 : List CellEndpoint := [
  ⟨4341270,4577139⟩,
  ⟨4340889,4576776⟩,
  ⟨4340508,4576413⟩,
  ⟨4340128,4576050⟩,
  ⟨4339748,4575688⟩,
  ⟨4339368,4575326⟩,
  ⟨4338989,4574964⟩,
  ⟨4338610,4574603⟩,
  ⟨4338231,4574242⟩,
  ⟨4337852,4573881⟩,
  ⟨4337474,4573520⟩,
  ⟨4337096,4573160⟩,
  ⟨4336718,4572800⟩,
  ⟨4336341,4572440⟩,
  ⟨4335964,4572081⟩,
  ⟨4335587,4571722⟩,
  ⟨4335211,4571363⟩,
  ⟨4334835,4571004⟩,
  ⟨4334459,4570646⟩,
  ⟨4334083,4570288⟩,
  ⟨4333708,4569930⟩,
  ⟨4333333,4569572⟩,
  ⟨4332958,4569215⟩,
  ⟨4332584,4568858⟩,
  ⟨4332209,4568502⟩,
  ⟨4331835,4568145⟩,
  ⟨4331462,4567789⟩,
  ⟨4331089,4567433⟩,
  ⟨4330716,4567078⟩,
  ⟨4330343,4566722⟩,
  ⟨4329970,4566367⟩,
  ⟨4329598,4566013⟩
]

theorem screenA102700Block01152_01184 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01152 screenA102700Boundary01184 screenA102700Rows01152_01184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 1152 screenA102700Rows01152_01184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows01184_01216 : List CellEndpoint := [
  ⟨4329226,4565658⟩,
  ⟨4328855,4565304⟩,
  ⟨4328484,4564950⟩,
  ⟨4328113,4564597⟩,
  ⟨4327742,4564243⟩,
  ⟨4327371,4563890⟩,
  ⟨4327001,4563537⟩,
  ⟨4326631,4563185⟩,
  ⟨4326262,4562832⟩,
  ⟨4325892,4562480⟩,
  ⟨4325523,4562129⟩,
  ⟨4325155,4561777⟩,
  ⟨4324786,4561426⟩,
  ⟨4324418,4561075⟩,
  ⟨4324050,4560724⟩,
  ⟨4323682,4560374⟩,
  ⟨4323315,4560024⟩,
  ⟨4322948,4559674⟩,
  ⟨4322581,4559325⟩,
  ⟨4322215,4558975⟩,
  ⟨4321848,4558626⟩,
  ⟨4321482,4558277⟩,
  ⟨4321117,4557929⟩,
  ⟨4320751,4557581⟩,
  ⟨4320386,4557233⟩,
  ⟨4320021,4556885⟩,
  ⟨4319656,4556537⟩,
  ⟨4319292,4556190⟩,
  ⟨4318928,4555843⟩,
  ⟨4318564,4555496⟩,
  ⟨4318201,4555150⟩,
  ⟨4317837,4554804⟩
]

theorem screenA102700Block01184_01216 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01184 screenA102700Boundary01216 screenA102700Rows01184_01216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 1184 screenA102700Rows01184_01216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows01216_01248 : List CellEndpoint := [
  ⟨4317475,4554458⟩,
  ⟨4317112,4554112⟩,
  ⟨4316749,4553767⟩,
  ⟨4316387,4553422⟩,
  ⟨4316025,4553077⟩,
  ⟨4315664,4552732⟩,
  ⟨4315302,4552388⟩,
  ⟨4314941,4552044⟩,
  ⟨4314580,4551700⟩,
  ⟨4314220,4551357⟩,
  ⟨4313859,4551013⟩,
  ⟨4313499,4550670⟩,
  ⟨4313140,4550327⟩,
  ⟨4312780,4549985⟩,
  ⟨4312421,4549642⟩,
  ⟨4312062,4549300⟩,
  ⟨4311703,4548959⟩,
  ⟨4311345,4548617⟩,
  ⟨4310987,4548276⟩,
  ⟨4310629,4547935⟩,
  ⟨4310271,4547594⟩,
  ⟨4309914,4547253⟩,
  ⟨4309556,4546913⟩,
  ⟨4309200,4546573⟩,
  ⟨4308843,4546233⟩,
  ⟨4308487,4545894⟩,
  ⟨4308131,4545555⟩,
  ⟨4307775,4545216⟩,
  ⟨4307419,4544877⟩,
  ⟨4307064,4544538⟩,
  ⟨4306709,4544200⟩,
  ⟨4306354,4543862⟩
]

theorem screenA102700Block01216_01248 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01216 screenA102700Boundary01248 screenA102700Rows01216_01248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 1216 screenA102700Rows01216_01248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows01248_01280 : List CellEndpoint := [
  ⟨4305999,4543524⟩,
  ⟨4305645,4543187⟩,
  ⟨4305291,4542849⟩,
  ⟨4304937,4542512⟩,
  ⟨4304584,4542176⟩,
  ⟨4304231,4541839⟩,
  ⟨4303878,4541503⟩,
  ⟨4303525,4541167⟩,
  ⟨4303172,4540831⟩,
  ⟨4302820,4540495⟩,
  ⟨4302468,4540160⟩,
  ⟨4302116,4539825⟩,
  ⟨4301765,4539490⟩,
  ⟨4301414,4539155⟩,
  ⟨4301063,4538821⟩,
  ⟨4300712,4538487⟩,
  ⟨4300361,4538153⟩,
  ⟨4300011,4537820⟩,
  ⟨4299661,4537486⟩,
  ⟨4299312,4537153⟩,
  ⟨4298962,4536820⟩,
  ⟨4298613,4536487⟩,
  ⟨4298264,4536155⟩,
  ⟨4297915,4535823⟩,
  ⟨4297567,4535491⟩,
  ⟨4297218,4535159⟩,
  ⟨4296870,4534828⟩,
  ⟨4296523,4534497⟩,
  ⟨4296175,4534166⟩,
  ⟨4295828,4533835⟩,
  ⟨4295481,4533504⟩,
  ⟨4295134,4533174⟩
]

theorem screenA102700Block01248_01280 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01248 screenA102700Boundary01280 screenA102700Rows01248_01280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 1248 screenA102700Rows01248_01280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows01280_01312 : List CellEndpoint := [
  ⟨4294788,4532844⟩,
  ⟨4294441,4532514⟩,
  ⟨4294095,4532185⟩,
  ⟨4293750,4531855⟩,
  ⟨4293404,4531526⟩,
  ⟨4293059,4531197⟩,
  ⟨4292714,4530869⟩,
  ⟨4292369,4530540⟩,
  ⟨4292024,4530212⟩,
  ⟨4291680,4529884⟩,
  ⟨4291336,4529556⟩,
  ⟨4290992,4529229⟩,
  ⟨4290649,4528902⟩,
  ⟨4290305,4528575⟩,
  ⟨4289962,4528248⟩,
  ⟨4289619,4527921⟩,
  ⟨4289277,4527595⟩,
  ⟨4288934,4527269⟩,
  ⟨4288592,4526943⟩,
  ⟨4288250,4526617⟩,
  ⟨4287909,4526292⟩,
  ⟨4287567,4525967⟩,
  ⟨4287226,4525642⟩,
  ⟨4286885,4525317⟩,
  ⟨4286544,4524993⟩,
  ⟨4286204,4524668⟩,
  ⟨4285863,4524344⟩,
  ⟨4285523,4524021⟩,
  ⟨4285184,4523697⟩,
  ⟨4284844,4523374⟩,
  ⟨4284505,4523051⟩,
  ⟨4284166,4522728⟩
]

theorem screenA102700Block01280_01312 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01280 screenA102700Boundary01312 screenA102700Rows01280_01312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 1280 screenA102700Rows01280_01312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows01312_01344 : List CellEndpoint := [
  ⟨4283827,4522405⟩,
  ⟨4283488,4522083⟩,
  ⟨4283150,4521760⟩,
  ⟨4282812,4521438⟩,
  ⟨4282474,4521117⟩,
  ⟨4282136,4520795⟩,
  ⟨4281799,4520474⟩,
  ⟨4281461,4520153⟩,
  ⟨4281124,4519832⟩,
  ⟨4280788,4519511⟩,
  ⟨4280451,4519191⟩,
  ⟨4280115,4518870⟩,
  ⟨4279779,4518550⟩,
  ⟨4279443,4518231⟩,
  ⟨4279107,4517911⟩,
  ⟨4278772,4517592⟩,
  ⟨4278437,4517273⟩,
  ⟨4278102,4516954⟩,
  ⟨4277767,4516635⟩,
  ⟨4277433,4516316⟩,
  ⟨4277099,4515998⟩,
  ⟨4276765,4515680⟩,
  ⟨4276431,4515362⟩,
  ⟨4276097,4515045⟩,
  ⟨4275764,4514727⟩,
  ⟨4275431,4514410⟩,
  ⟨4275098,4514093⟩,
  ⟨4274765,4513777⟩,
  ⟨4274433,4513460⟩,
  ⟨4274101,4513144⟩,
  ⟨4273769,4512828⟩,
  ⟨4273437,4512512⟩
]

theorem screenA102700Block01312_01344 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01312 screenA102700Boundary01344 screenA102700Rows01312_01344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 1312 screenA102700Rows01312_01344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows01344_01376 : List CellEndpoint := [
  ⟨4273105,4512196⟩,
  ⟨4272774,4511881⟩,
  ⟨4272443,4511566⟩,
  ⟨4272112,4511251⟩,
  ⟨4271781,4510936⟩,
  ⟨4271451,4510621⟩,
  ⟨4271121,4510307⟩,
  ⟨4270791,4509993⟩,
  ⟨4270461,4509679⟩,
  ⟨4270131,4509365⟩,
  ⟨4269802,4509052⟩,
  ⟨4269473,4508738⟩,
  ⟨4269144,4508425⟩,
  ⟨4268815,4508112⟩,
  ⟨4268487,4507800⟩,
  ⟨4268159,4507487⟩,
  ⟨4267831,4507175⟩,
  ⟨4267503,4506863⟩,
  ⟨4267175,4506551⟩,
  ⟨4266848,4506239⟩,
  ⟨4266521,4505928⟩,
  ⟨4266194,4505617⟩,
  ⟨4265867,4505306⟩,
  ⟨4265541,4504995⟩,
  ⟨4265214,4504684⟩,
  ⟨4264888,4504374⟩,
  ⟨4264563,4504064⟩,
  ⟨4264237,4503754⟩,
  ⟨4263911,4503444⟩,
  ⟨4263586,4503135⟩,
  ⟨4263261,4502825⟩,
  ⟨4262937,4502516⟩
]

theorem screenA102700Block01344_01376 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01344 screenA102700Boundary01376 screenA102700Rows01344_01376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 1344 screenA102700Rows01344_01376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows01376_01408 : List CellEndpoint := [
  ⟨4262612,4502207⟩,
  ⟨4262288,4501898⟩,
  ⟨4261963,4501590⟩,
  ⟨4261640,4501282⟩,
  ⟨4261316,4500973⟩,
  ⟨4260992,4500666⟩,
  ⟨4260669,4500358⟩,
  ⟨4260346,4500050⟩,
  ⟨4260023,4499743⟩,
  ⟨4259700,4499436⟩,
  ⟨4259378,4499129⟩,
  ⟨4259056,4498822⟩,
  ⟨4258734,4498516⟩,
  ⟨4258412,4498210⟩,
  ⟨4258090,4497903⟩,
  ⟨4257769,4497598⟩,
  ⟨4257448,4497292⟩,
  ⟨4257127,4496986⟩,
  ⟨4256806,4496681⟩,
  ⟨4256485,4496376⟩,
  ⟨4256165,4496071⟩,
  ⟨4255845,4495766⟩,
  ⟨4255525,4495462⟩,
  ⟨4255205,4495158⟩,
  ⟨4254886,4494854⟩,
  ⟨4254566,4494550⟩,
  ⟨4254247,4494246⟩,
  ⟨4253928,4493943⟩,
  ⟨4253610,4493639⟩,
  ⟨4253291,4493336⟩,
  ⟨4252973,4493033⟩,
  ⟨4252655,4492731⟩
]

theorem screenA102700Block01376_01408 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01376 screenA102700Boundary01408 screenA102700Rows01376_01408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 1376 screenA102700Rows01376_01408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows01408_01440 : List CellEndpoint := [
  ⟨4252337,4492428⟩,
  ⟨4252019,4492126⟩,
  ⟨4251702,4491824⟩,
  ⟨4251385,4491522⟩,
  ⟨4251067,4491220⟩,
  ⟨4250751,4490918⟩,
  ⟨4250434,4490617⟩,
  ⟨4250117,4490316⟩,
  ⟨4249801,4490015⟩,
  ⟨4249485,4489714⟩,
  ⟨4249169,4489414⟩,
  ⟨4248854,4489113⟩,
  ⟨4248538,4488813⟩,
  ⟨4248223,4488513⟩,
  ⟨4247908,4488213⟩,
  ⟨4247593,4487914⟩,
  ⟨4247278,4487614⟩,
  ⟨4246964,4487315⟩,
  ⟨4246650,4487016⟩,
  ⟨4246336,4486717⟩,
  ⟨4246022,4486419⟩,
  ⟨4245708,4486120⟩,
  ⟨4245395,4485822⟩,
  ⟨4245081,4485524⟩,
  ⟨4244768,4485226⟩,
  ⟨4244455,4484928⟩,
  ⟨4244143,4484631⟩,
  ⟨4243830,4484333⟩,
  ⟨4243518,4484036⟩,
  ⟨4243206,4483739⟩,
  ⟨4242894,4483443⟩,
  ⟨4242582,4483146⟩
]

theorem screenA102700Block01408_01440 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01408 screenA102700Boundary01440 screenA102700Rows01408_01440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 1408 screenA102700Rows01408_01440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows01440_01472 : List CellEndpoint := [
  ⟨4242271,4482850⟩,
  ⟨4241959,4482553⟩,
  ⟨4241648,4482257⟩,
  ⟨4241337,4481962⟩,
  ⟨4241027,4481666⟩,
  ⟨4240716,4481371⟩,
  ⟨4240406,4481075⟩,
  ⟨4240096,4480780⟩,
  ⟨4239786,4480485⟩,
  ⟨4239476,4480191⟩,
  ⟨4239167,4479896⟩,
  ⟨4238857,4479602⟩,
  ⟨4238548,4479308⟩,
  ⟨4238239,4479014⟩,
  ⟨4237930,4478720⟩,
  ⟨4237622,4478427⟩,
  ⟨4237313,4478133⟩,
  ⟨4237005,4477840⟩,
  ⟨4236697,4477547⟩,
  ⟨4236389,4477254⟩,
  ⟨4236082,4476961⟩,
  ⟨4235774,4476669⟩,
  ⟨4235467,4476377⟩,
  ⟨4235160,4476084⟩,
  ⟨4234853,4475793⟩,
  ⟨4234546,4475501⟩,
  ⟨4234240,4475209⟩,
  ⟨4233933,4474918⟩,
  ⟨4233627,4474627⟩,
  ⟨4233321,4474336⟩,
  ⟨4233016,4474045⟩,
  ⟨4232710,4473754⟩
]

theorem screenA102700Block01440_01472 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01440 screenA102700Boundary01472 screenA102700Rows01440_01472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 1440 screenA102700Rows01440_01472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows01472_01504 : List CellEndpoint := [
  ⟨4232405,4473464⟩,
  ⟨4232099,4473173⟩,
  ⟨4231794,4472883⟩,
  ⟨4231490,4472593⟩,
  ⟨4231185,4472304⟩,
  ⟨4230881,4472014⟩,
  ⟨4230576,4471725⟩,
  ⟨4230272,4471435⟩,
  ⟨4229968,4471146⟩,
  ⟨4229665,4470857⟩,
  ⟨4229361,4470569⟩,
  ⟨4229058,4470280⟩,
  ⟨4228755,4469992⟩,
  ⟨4228452,4469704⟩,
  ⟨4228149,4469416⟩,
  ⟨4227846,4469128⟩,
  ⟨4227544,4468840⟩,
  ⟨4227242,4468553⟩,
  ⟨4226940,4468265⟩,
  ⟨4226638,4467978⟩,
  ⟨4226336,4467691⟩,
  ⟨4226035,4467405⟩,
  ⟨4225733,4467118⟩,
  ⟨4225432,4466832⟩,
  ⟨4225131,4466545⟩,
  ⟨4224830,4466259⟩,
  ⟨4224530,4465974⟩,
  ⟨4224230,4465688⟩,
  ⟨4223929,4465402⟩,
  ⟨4223629,4465117⟩,
  ⟨4223329,4464832⟩,
  ⟨4223030,4464547⟩
]

theorem screenA102700Block01472_01504 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01472 screenA102700Boundary01504 screenA102700Rows01472_01504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 1472 screenA102700Rows01472_01504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows01504_01536 : List CellEndpoint := [
  ⟨4222730,4464262⟩,
  ⟨4222431,4463977⟩,
  ⟨4222132,4463693⟩,
  ⟨4221833,4463408⟩,
  ⟨4221534,4463124⟩,
  ⟨4221235,4462840⟩,
  ⟨4220937,4462557⟩,
  ⟨4220639,4462273⟩,
  ⟨4220341,4461989⟩,
  ⟨4220043,4461706⟩,
  ⟨4219745,4461423⟩,
  ⟨4219447,4461140⟩,
  ⟨4219150,4460857⟩,
  ⟨4218853,4460575⟩,
  ⟨4218556,4460292⟩,
  ⟨4218259,4460010⟩,
  ⟨4217962,4459728⟩,
  ⟨4217666,4459446⟩,
  ⟨4217370,4459164⟩,
  ⟨4217074,4458883⟩,
  ⟨4216778,4458601⟩,
  ⟨4216482,4458320⟩,
  ⟨4216186,4458039⟩,
  ⟨4215891,4457758⟩,
  ⟨4215596,4457477⟩,
  ⟨4215300,4457197⟩,
  ⟨4215006,4456916⟩,
  ⟨4214711,4456636⟩,
  ⟨4214416,4456356⟩,
  ⟨4214122,4456076⟩,
  ⟨4213828,4455796⟩,
  ⟨4213534,4455516⟩
]

theorem screenA102700Block01504_01536 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01504 screenA102700Boundary01536 screenA102700Rows01504_01536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 1504 screenA102700Rows01504_01536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows01024_01088 : List CellEndpoint := screenA102700Rows01024_01056++screenA102700Rows01056_01088
theorem screenA102700Block01024_01088 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01024 screenA102700Boundary01088 screenA102700Rows01024_01088 :=
  screenA102700Block01024_01056.append screenA102700Block01056_01088

def screenA102700Rows01088_01152 : List CellEndpoint := screenA102700Rows01088_01120++screenA102700Rows01120_01152
theorem screenA102700Block01088_01152 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01088 screenA102700Boundary01152 screenA102700Rows01088_01152 :=
  screenA102700Block01088_01120.append screenA102700Block01120_01152

def screenA102700Rows01024_01152 : List CellEndpoint := screenA102700Rows01024_01088++screenA102700Rows01088_01152
theorem screenA102700Block01024_01152 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01024 screenA102700Boundary01152 screenA102700Rows01024_01152 :=
  screenA102700Block01024_01088.append screenA102700Block01088_01152

def screenA102700Rows01152_01216 : List CellEndpoint := screenA102700Rows01152_01184++screenA102700Rows01184_01216
theorem screenA102700Block01152_01216 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01152 screenA102700Boundary01216 screenA102700Rows01152_01216 :=
  screenA102700Block01152_01184.append screenA102700Block01184_01216

def screenA102700Rows01216_01280 : List CellEndpoint := screenA102700Rows01216_01248++screenA102700Rows01248_01280
theorem screenA102700Block01216_01280 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01216 screenA102700Boundary01280 screenA102700Rows01216_01280 :=
  screenA102700Block01216_01248.append screenA102700Block01248_01280

def screenA102700Rows01152_01280 : List CellEndpoint := screenA102700Rows01152_01216++screenA102700Rows01216_01280
theorem screenA102700Block01152_01280 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01152 screenA102700Boundary01280 screenA102700Rows01152_01280 :=
  screenA102700Block01152_01216.append screenA102700Block01216_01280

def screenA102700Rows01024_01280 : List CellEndpoint := screenA102700Rows01024_01152++screenA102700Rows01152_01280
theorem screenA102700Block01024_01280 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01024 screenA102700Boundary01280 screenA102700Rows01024_01280 :=
  screenA102700Block01024_01152.append screenA102700Block01152_01280

def screenA102700Rows01280_01344 : List CellEndpoint := screenA102700Rows01280_01312++screenA102700Rows01312_01344
theorem screenA102700Block01280_01344 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01280 screenA102700Boundary01344 screenA102700Rows01280_01344 :=
  screenA102700Block01280_01312.append screenA102700Block01312_01344

def screenA102700Rows01344_01408 : List CellEndpoint := screenA102700Rows01344_01376++screenA102700Rows01376_01408
theorem screenA102700Block01344_01408 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01344 screenA102700Boundary01408 screenA102700Rows01344_01408 :=
  screenA102700Block01344_01376.append screenA102700Block01376_01408

def screenA102700Rows01280_01408 : List CellEndpoint := screenA102700Rows01280_01344++screenA102700Rows01344_01408
theorem screenA102700Block01280_01408 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01280 screenA102700Boundary01408 screenA102700Rows01280_01408 :=
  screenA102700Block01280_01344.append screenA102700Block01344_01408

def screenA102700Rows01408_01472 : List CellEndpoint := screenA102700Rows01408_01440++screenA102700Rows01440_01472
theorem screenA102700Block01408_01472 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01408 screenA102700Boundary01472 screenA102700Rows01408_01472 :=
  screenA102700Block01408_01440.append screenA102700Block01440_01472

def screenA102700Rows01472_01536 : List CellEndpoint := screenA102700Rows01472_01504++screenA102700Rows01504_01536
theorem screenA102700Block01472_01536 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01472 screenA102700Boundary01536 screenA102700Rows01472_01536 :=
  screenA102700Block01472_01504.append screenA102700Block01504_01536

def screenA102700Rows01408_01536 : List CellEndpoint := screenA102700Rows01408_01472++screenA102700Rows01472_01536
theorem screenA102700Block01408_01536 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01408 screenA102700Boundary01536 screenA102700Rows01408_01536 :=
  screenA102700Block01408_01472.append screenA102700Block01472_01536

def screenA102700Rows01280_01536 : List CellEndpoint := screenA102700Rows01280_01408++screenA102700Rows01408_01536
theorem screenA102700Block01280_01536 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01280 screenA102700Boundary01536 screenA102700Rows01280_01536 :=
  screenA102700Block01280_01408.append screenA102700Block01408_01536

def screenA102700Rows01024_01536 : List CellEndpoint := screenA102700Rows01024_01280++screenA102700Rows01280_01536
theorem screenA102700Block01024_01536 : GridCertificateBlock screenA102700Parameters screenA102700Boundary01024 screenA102700Boundary01536 screenA102700Rows01024_01536 :=
  screenA102700Block01024_01280.append screenA102700Block01280_01536

end V8.RealModel.ScreenGrid
