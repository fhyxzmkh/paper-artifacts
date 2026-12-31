import V8Math.ScreenA111900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA111900Rows01024_01056 : List CellEndpoint := [
  ⟨4411805,4644419⟩,
  ⟨4411383,4644015⟩,
  ⟨4410961,4643613⟩,
  ⟨4410539,4643210⟩,
  ⟨4410118,4642808⟩,
  ⟨4409698,4642407⟩,
  ⟨4409277,4642005⟩,
  ⟨4408857,4641604⟩,
  ⟨4408438,4641204⟩,
  ⟨4408018,4640804⟩,
  ⟨4407600,4640404⟩,
  ⟨4407181,4640004⟩,
  ⟨4406763,4639605⟩,
  ⟨4406345,4639206⟩,
  ⟨4405928,4638808⟩,
  ⟨4405511,4638410⟩,
  ⟨4405094,4638012⟩,
  ⟨4404678,4637615⟩,
  ⟨4404262,4637218⟩,
  ⟨4403846,4636821⟩,
  ⟨4403431,4636425⟩,
  ⟨4403016,4636029⟩,
  ⟨4402602,4635633⟩,
  ⟨4402188,4635238⟩,
  ⟨4401774,4634843⟩,
  ⟨4401361,4634448⟩,
  ⟨4400948,4634054⟩,
  ⟨4400535,4633660⟩,
  ⟨4400123,4633266⟩,
  ⟨4399711,4632873⟩,
  ⟨4399299,4632480⟩,
  ⟨4398888,4632088⟩
]

theorem screenA111900Block01024_01056 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01024 screenA111900Boundary01056 screenA111900Rows01024_01056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 1024 screenA111900Rows01024_01056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows01056_01088 : List CellEndpoint := [
  ⟨4398477,4631695⟩,
  ⟨4398066,4631304⟩,
  ⟨4397656,4630912⟩,
  ⟨4397246,4630521⟩,
  ⟨4396837,4630130⟩,
  ⟨4396428,4629740⟩,
  ⟨4396019,4629349⟩,
  ⟨4395610,4628960⟩,
  ⟨4395202,4628570⟩,
  ⟨4394795,4628181⟩,
  ⟨4394387,4627792⟩,
  ⟨4393980,4627404⟩,
  ⟨4393573,4627015⟩,
  ⟨4393167,4626628⟩,
  ⟨4392761,4626240⟩,
  ⟨4392355,4625853⟩,
  ⟨4391950,4625466⟩,
  ⟨4391545,4625080⟩,
  ⟨4391140,4624693⟩,
  ⟨4390736,4624308⟩,
  ⟨4390332,4623922⟩,
  ⟨4389929,4623537⟩,
  ⟨4389525,4623152⟩,
  ⟨4389122,4622767⟩,
  ⟨4388720,4622383⟩,
  ⟨4388318,4621999⟩,
  ⟨4387916,4621616⟩,
  ⟨4387514,4621233⟩,
  ⟨4387113,4620850⟩,
  ⟨4386712,4620467⟩,
  ⟨4386311,4620085⟩,
  ⟨4385911,4619703⟩
]

theorem screenA111900Block01056_01088 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01056 screenA111900Boundary01088 screenA111900Rows01056_01088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 1056 screenA111900Rows01056_01088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows01088_01120 : List CellEndpoint := [
  ⟨4385511,4619321⟩,
  ⟨4385112,4618940⟩,
  ⟨4384712,4618559⟩,
  ⟨4384313,4618178⟩,
  ⟨4383915,4617798⟩,
  ⟨4383517,4617418⟩,
  ⟨4383119,4617038⟩,
  ⟨4382721,4616659⟩,
  ⟨4382324,4616280⟩,
  ⟨4381927,4615901⟩,
  ⟨4381530,4615523⟩,
  ⟨4381134,4615145⟩,
  ⟨4380738,4614767⟩,
  ⟨4380343,4614389⟩,
  ⟨4379947,4614012⟩,
  ⟨4379552,4613635⟩,
  ⟨4379158,4613259⟩,
  ⟨4378763,4612883⟩,
  ⟨4378369,4612507⟩,
  ⟨4377976,4612131⟩,
  ⟨4377582,4611756⟩,
  ⟨4377189,4611381⟩,
  ⟨4376797,4611006⟩,
  ⟨4376404,4610632⟩,
  ⟨4376012,4610258⟩,
  ⟨4375620,4609884⟩,
  ⟨4375229,4609511⟩,
  ⟨4374838,4609138⟩,
  ⟨4374447,4608765⟩,
  ⟨4374057,4608392⟩,
  ⟨4373667,4608020⟩,
  ⟨4373277,4607648⟩
]

theorem screenA111900Block01088_01120 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01088 screenA111900Boundary01120 screenA111900Rows01088_01120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 1088 screenA111900Rows01088_01120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows01120_01152 : List CellEndpoint := [
  ⟨4372887,4607277⟩,
  ⟨4372498,4606905⟩,
  ⟨4372109,4606534⟩,
  ⟨4371721,4606164⟩,
  ⟨4371332,4605793⟩,
  ⟨4370944,4605423⟩,
  ⟨4370557,4605053⟩,
  ⟨4370169,4604684⟩,
  ⟨4369782,4604315⟩,
  ⟨4369396,4603946⟩,
  ⟨4369009,4603577⟩,
  ⟨4368623,4603209⟩,
  ⟨4368237,4602841⟩,
  ⟨4367852,4602473⟩,
  ⟨4367467,4602106⟩,
  ⟨4367082,4601739⟩,
  ⟨4366698,4601372⟩,
  ⟨4366313,4601006⟩,
  ⟨4365929,4600639⟩,
  ⟨4365546,4600273⟩,
  ⟨4365163,4599908⟩,
  ⟨4364780,4599543⟩,
  ⟨4364397,4599178⟩,
  ⟨4364014,4598813⟩,
  ⟨4363632,4598448⟩,
  ⟨4363251,4598084⟩,
  ⟨4362869,4597720⟩,
  ⟨4362488,4597357⟩,
  ⟨4362107,4596993⟩,
  ⟨4361726,4596630⟩,
  ⟨4361346,4596268⟩,
  ⟨4360966,4595905⟩
]

theorem screenA111900Block01120_01152 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01120 screenA111900Boundary01152 screenA111900Rows01120_01152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 1120 screenA111900Rows01120_01152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows01152_01184 : List CellEndpoint := [
  ⟨4360587,4595543⟩,
  ⟨4360207,4595181⟩,
  ⟨4359828,4594820⟩,
  ⟨4359449,4594459⟩,
  ⟨4359071,4594098⟩,
  ⟨4358693,4593737⟩,
  ⟨4358315,4593377⟩,
  ⟨4357937,4593016⟩,
  ⟨4357560,4592657⟩,
  ⟨4357183,4592297⟩,
  ⟨4356806,4591938⟩,
  ⟨4356430,4591579⟩,
  ⟨4356054,4591220⟩,
  ⟨4355678,4590862⟩,
  ⟨4355302,4590504⟩,
  ⟨4354927,4590146⟩,
  ⟨4354552,4589788⟩,
  ⟨4354177,4589431⟩,
  ⟨4353803,4589074⟩,
  ⟨4353429,4588717⟩,
  ⟨4353055,4588361⟩,
  ⟨4352682,4588005⟩,
  ⟨4352308,4587649⟩,
  ⟨4351936,4587293⟩,
  ⟨4351563,4586938⟩,
  ⟨4351191,4586583⟩,
  ⟨4350818,4586228⟩,
  ⟨4350447,4585873⟩,
  ⟨4350075,4585519⟩,
  ⟨4349704,4585165⟩,
  ⟨4349333,4584811⟩,
  ⟨4348962,4584458⟩
]

theorem screenA111900Block01152_01184 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01152 screenA111900Boundary01184 screenA111900Rows01152_01184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 1152 screenA111900Rows01152_01184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows01184_01216 : List CellEndpoint := [
  ⟨4348592,4584105⟩,
  ⟨4348222,4583752⟩,
  ⟨4347852,4583399⟩,
  ⟨4347483,4583047⟩,
  ⟨4347114,4582695⟩,
  ⟨4346745,4582343⟩,
  ⟨4346376,4581992⟩,
  ⟨4346008,4581641⟩,
  ⟨4345639,4581290⟩,
  ⟨4345272,4580939⟩,
  ⟨4344904,4580588⟩,
  ⟨4344537,4580238⟩,
  ⟨4344170,4579888⟩,
  ⟨4343803,4579539⟩,
  ⟨4343437,4579189⟩,
  ⟨4343071,4578840⟩,
  ⟨4342705,4578492⟩,
  ⟨4342339,4578143⟩,
  ⟨4341974,4577795⟩,
  ⟨4341609,4577447⟩,
  ⟨4341244,4577099⟩,
  ⟨4340880,4576751⟩,
  ⟨4340515,4576404⟩,
  ⟨4340151,4576057⟩,
  ⟨4339788,4575710⟩,
  ⟨4339424,4575364⟩,
  ⟨4339061,4575018⟩,
  ⟨4338698,4574672⟩,
  ⟨4338336,4574326⟩,
  ⟨4337973,4573981⟩,
  ⟨4337611,4573636⟩,
  ⟨4337250,4573291⟩
]

theorem screenA111900Block01184_01216 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01184 screenA111900Boundary01216 screenA111900Rows01184_01216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 1184 screenA111900Rows01184_01216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows01216_01248 : List CellEndpoint := [
  ⟨4336888,4572946⟩,
  ⟨4336527,4572602⟩,
  ⟨4336166,4572258⟩,
  ⟨4335805,4571914⟩,
  ⟨4335445,4571570⟩,
  ⟨4335085,4571227⟩,
  ⟨4334725,4570884⟩,
  ⟨4334365,4570541⟩,
  ⟨4334006,4570199⟩,
  ⟨4333647,4569856⟩,
  ⟨4333288,4569514⟩,
  ⟨4332929,4569173⟩,
  ⟨4332571,4568831⟩,
  ⟨4332213,4568490⟩,
  ⟨4331855,4568149⟩,
  ⟨4331498,4567808⟩,
  ⟨4331141,4567467⟩,
  ⟨4330784,4567127⟩,
  ⟨4330427,4566787⟩,
  ⟨4330070,4566447⟩,
  ⟨4329714,4566108⟩,
  ⟨4329358,4565769⟩,
  ⟨4329003,4565430⟩,
  ⟨4328647,4565091⟩,
  ⟨4328292,4564752⟩,
  ⟨4327937,4564414⟩,
  ⟨4327583,4564076⟩,
  ⟨4327228,4563738⟩,
  ⟨4326874,4563401⟩,
  ⟨4326520,4563064⟩,
  ⟨4326167,4562727⟩,
  ⟨4325813,4562390⟩
]

theorem screenA111900Block01216_01248 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01216 screenA111900Boundary01248 screenA111900Rows01216_01248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 1216 screenA111900Rows01216_01248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows01248_01280 : List CellEndpoint := [
  ⟨4325460,4562053⟩,
  ⟨4325107,4561717⟩,
  ⟨4324755,4561381⟩,
  ⟨4324402,4561045⟩,
  ⟨4324050,4560710⟩,
  ⟨4323699,4560374⟩,
  ⟨4323347,4560039⟩,
  ⟨4322996,4559705⟩,
  ⟨4322645,4559370⟩,
  ⟨4322294,4559036⟩,
  ⟨4321943,4558702⟩,
  ⟨4321593,4558368⟩,
  ⟨4321243,4558034⟩,
  ⟨4320893,4557701⟩,
  ⟨4320544,4557368⟩,
  ⟨4320194,4557035⟩,
  ⟨4319845,4556702⟩,
  ⟨4319497,4556370⟩,
  ⟨4319148,4556038⟩,
  ⟨4318800,4555706⟩,
  ⟨4318452,4555374⟩,
  ⟨4318104,4555043⟩,
  ⟨4317756,4554712⟩,
  ⟨4317409,4554381⟩,
  ⟨4317062,4554050⟩,
  ⟨4316715,4553720⟩,
  ⟨4316369,4553389⟩,
  ⟨4316022,4553059⟩,
  ⟨4315676,4552730⟩,
  ⟨4315331,4552400⟩,
  ⟨4314985,4552071⟩,
  ⟨4314640,4551742⟩
]

theorem screenA111900Block01248_01280 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01248 screenA111900Boundary01280 screenA111900Rows01248_01280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 1248 screenA111900Rows01248_01280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows01280_01312 : List CellEndpoint := [
  ⟨4314295,4551413⟩,
  ⟨4313950,4551084⟩,
  ⟨4313605,4550756⟩,
  ⟨4313261,4550428⟩,
  ⟨4312917,4550100⟩,
  ⟨4312573,4549773⟩,
  ⟨4312229,4549445⟩,
  ⟨4311886,4549118⟩,
  ⟨4311543,4548791⟩,
  ⟨4311200,4548464⟩,
  ⟨4310857,4548138⟩,
  ⟨4310515,4547812⟩,
  ⟨4310173,4547486⟩,
  ⟨4309831,4547160⟩,
  ⟨4309489,4546834⟩,
  ⟨4309148,4546509⟩,
  ⟨4308806,4546184⟩,
  ⟨4308465,4545859⟩,
  ⟨4308125,4545534⟩,
  ⟨4307784,4545210⟩,
  ⟨4307444,4544886⟩,
  ⟨4307104,4544562⟩,
  ⟨4306764,4544238⟩,
  ⟨4306425,4543915⟩,
  ⟨4306085,4543591⟩,
  ⟨4305746,4543268⟩,
  ⟨4305407,4542946⟩,
  ⟨4305069,4542623⟩,
  ⟨4304730,4542301⟩,
  ⟨4304392,4541978⟩,
  ⟨4304054,4541657⟩,
  ⟨4303717,4541335⟩
]

theorem screenA111900Block01280_01312 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01280 screenA111900Boundary01312 screenA111900Rows01280_01312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 1280 screenA111900Rows01280_01312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows01312_01344 : List CellEndpoint := [
  ⟨4303379,4541013⟩,
  ⟨4303042,4540692⟩,
  ⟨4302705,4540371⟩,
  ⟨4302368,4540050⟩,
  ⟨4302032,4539730⟩,
  ⟨4301695,4539409⟩,
  ⟨4301359,4539089⟩,
  ⟨4301024,4538769⟩,
  ⟨4300688,4538450⟩,
  ⟨4300353,4538130⟩,
  ⟨4300017,4537811⟩,
  ⟨4299683,4537492⟩,
  ⟨4299348,4537173⟩,
  ⟨4299013,4536855⟩,
  ⟨4298679,4536536⟩,
  ⟨4298345,4536218⟩,
  ⟨4298012,4535900⟩,
  ⟨4297678,4535583⟩,
  ⟨4297345,4535265⟩,
  ⟨4297012,4534948⟩,
  ⟨4296679,4534631⟩,
  ⟨4296346,4534314⟩,
  ⟨4296014,4533997⟩,
  ⟨4295682,4533681⟩,
  ⟨4295350,4533365⟩,
  ⟨4295018,4533049⟩,
  ⟨4294686,4532733⟩,
  ⟨4294355,4532418⟩,
  ⟨4294024,4532102⟩,
  ⟨4293693,4531787⟩,
  ⟨4293363,4531472⟩,
  ⟨4293032,4531158⟩
]

theorem screenA111900Block01312_01344 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01312 screenA111900Boundary01344 screenA111900Rows01312_01344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 1312 screenA111900Rows01312_01344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows01344_01376 : List CellEndpoint := [
  ⟨4292702,4530843⟩,
  ⟨4292372,4530529⟩,
  ⟨4292042,4530215⟩,
  ⟨4291713,4529901⟩,
  ⟨4291384,4529588⟩,
  ⟨4291055,4529274⟩,
  ⟨4290726,4528961⟩,
  ⟨4290397,4528648⟩,
  ⟨4290069,4528335⟩,
  ⟨4289741,4528023⟩,
  ⟨4289413,4527710⟩,
  ⟨4289085,4527398⟩,
  ⟨4288757,4527086⟩,
  ⟨4288430,4526775⟩,
  ⟨4288103,4526463⟩,
  ⟨4287776,4526152⟩,
  ⟨4287450,4525841⟩,
  ⟨4287123,4525530⟩,
  ⟨4286797,4525219⟩,
  ⟨4286471,4524909⟩,
  ⟨4286145,4524599⟩,
  ⟨4285820,4524289⟩,
  ⟨4285494,4523979⟩,
  ⟨4285169,4523669⟩,
  ⟨4284844,4523360⟩,
  ⟨4284520,4523051⟩,
  ⟨4284195,4522742⟩,
  ⟨4283871,4522433⟩,
  ⟨4283547,4522124⟩,
  ⟨4283223,4521816⟩,
  ⟨4282899,4521508⟩,
  ⟨4282576,4521200⟩
]

theorem screenA111900Block01344_01376 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01344 screenA111900Boundary01376 screenA111900Rows01344_01376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 1344 screenA111900Rows01344_01376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows01376_01408 : List CellEndpoint := [
  ⟨4282253,4520892⟩,
  ⟨4281930,4520585⟩,
  ⟨4281607,4520277⟩,
  ⟨4281284,4519970⟩,
  ⟨4280962,4519663⟩,
  ⟨4280640,4519356⟩,
  ⟨4280318,4519050⟩,
  ⟨4279996,4518743⟩,
  ⟨4279675,4518437⟩,
  ⟨4279353,4518131⟩,
  ⟨4279032,4517826⟩,
  ⟨4278711,4517520⟩,
  ⟨4278391,4517215⟩,
  ⟨4278070,4516910⟩,
  ⟨4277750,4516605⟩,
  ⟨4277430,4516300⟩,
  ⟨4277110,4515996⟩,
  ⟨4276790,4515691⟩,
  ⟨4276471,4515387⟩,
  ⟨4276152,4515083⟩,
  ⟨4275833,4514779⟩,
  ⟨4275514,4514476⟩,
  ⟨4275195,4514173⟩,
  ⟨4274877,4513869⟩,
  ⟨4274559,4513567⟩,
  ⟨4274241,4513264⟩,
  ⟨4273923,4512961⟩,
  ⟨4273606,4512659⟩,
  ⟨4273288,4512357⟩,
  ⟨4272971,4512055⟩,
  ⟨4272654,4511753⟩,
  ⟨4272337,4511452⟩
]

theorem screenA111900Block01376_01408 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01376 screenA111900Boundary01408 screenA111900Rows01376_01408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 1376 screenA111900Rows01376_01408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows01408_01440 : List CellEndpoint := [
  ⟨4272021,4511150⟩,
  ⟨4271704,4510849⟩,
  ⟨4271388,4510548⟩,
  ⟨4271072,4510247⟩,
  ⟨4270757,4509947⟩,
  ⟨4270441,4509646⟩,
  ⟨4270126,4509346⟩,
  ⟨4269811,4509046⟩,
  ⟨4269496,4508746⟩,
  ⟨4269181,4508447⟩,
  ⟨4268866,4508147⟩,
  ⟨4268552,4507848⟩,
  ⟨4268238,4507549⟩,
  ⟨4267924,4507250⟩,
  ⟨4267610,4506952⟩,
  ⟨4267297,4506653⟩,
  ⟨4266983,4506355⟩,
  ⟨4266670,4506057⟩,
  ⟨4266357,4505759⟩,
  ⟨4266045,4505461⟩,
  ⟨4265732,4505164⟩,
  ⟨4265420,4504866⟩,
  ⟨4265108,4504569⟩,
  ⟨4264796,4504272⟩,
  ⟨4264484,4503976⟩,
  ⟨4264172,4503679⟩,
  ⟨4263861,4503383⟩,
  ⟨4263550,4503087⟩,
  ⟨4263239,4502791⟩,
  ⟨4262928,4502495⟩,
  ⟨4262618,4502199⟩,
  ⟨4262307,4501904⟩
]

theorem screenA111900Block01408_01440 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01408 screenA111900Boundary01440 screenA111900Rows01408_01440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 1408 screenA111900Rows01408_01440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows01440_01472 : List CellEndpoint := [
  ⟨4261997,4501608⟩,
  ⟨4261687,4501313⟩,
  ⟨4261377,4501019⟩,
  ⟨4261068,4500724⟩,
  ⟨4260758,4500429⟩,
  ⟨4260449,4500135⟩,
  ⟨4260140,4499841⟩,
  ⟨4259831,4499547⟩,
  ⟨4259522,4499253⟩,
  ⟨4259214,4498960⟩,
  ⟨4258906,4498666⟩,
  ⟨4258598,4498373⟩,
  ⟨4258290,4498080⟩,
  ⟨4257982,4497787⟩,
  ⟨4257675,4497495⟩,
  ⟨4257367,4497202⟩,
  ⟨4257060,4496910⟩,
  ⟨4256753,4496618⟩,
  ⟨4256447,4496326⟩,
  ⟨4256140,4496034⟩,
  ⟨4255834,4495743⟩,
  ⟨4255528,4495451⟩,
  ⟨4255222,4495160⟩,
  ⟨4254916,4494869⟩,
  ⟨4254610,4494578⟩,
  ⟨4254305,4494288⟩,
  ⟨4254000,4493997⟩,
  ⟨4253695,4493707⟩,
  ⟨4253390,4493417⟩,
  ⟨4253085,4493127⟩,
  ⟨4252781,4492837⟩,
  ⟨4252477,4492548⟩
]

theorem screenA111900Block01440_01472 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01440 screenA111900Boundary01472 screenA111900Rows01440_01472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 1440 screenA111900Rows01440_01472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows01472_01504 : List CellEndpoint := [
  ⟨4252173,4492258⟩,
  ⟨4251869,4491969⟩,
  ⟨4251565,4491680⟩,
  ⟨4251261,4491391⟩,
  ⟨4250958,4491103⟩,
  ⟨4250655,4490814⟩,
  ⟨4250352,4490526⟩,
  ⟨4250049,4490238⟩,
  ⟨4249747,4489950⟩,
  ⟨4249444,4489662⟩,
  ⟨4249142,4489375⟩,
  ⟨4248840,4489087⟩,
  ⟨4248538,4488800⟩,
  ⟨4248236,4488513⟩,
  ⟨4247935,4488226⟩,
  ⟨4247634,4487939⟩,
  ⟨4247332,4487653⟩,
  ⟨4247032,4487366⟩,
  ⟨4246731,4487080⟩,
  ⟨4246430,4486794⟩,
  ⟨4246130,4486509⟩,
  ⟨4245830,4486223⟩,
  ⟨4245530,4485937⟩,
  ⟨4245230,4485652⟩,
  ⟨4244930,4485367⟩,
  ⟨4244631,4485082⟩,
  ⟨4244331,4484797⟩,
  ⟨4244032,4484513⟩,
  ⟨4243733,4484228⟩,
  ⟨4243434,4483944⟩,
  ⟨4243136,4483660⟩,
  ⟨4242837,4483376⟩
]

theorem screenA111900Block01472_01504 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01472 screenA111900Boundary01504 screenA111900Rows01472_01504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 1472 screenA111900Rows01472_01504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows01504_01536 : List CellEndpoint := [
  ⟨4242539,4483092⟩,
  ⟨4242241,4482809⟩,
  ⟨4241943,4482525⟩,
  ⟨4241646,4482242⟩,
  ⟨4241348,4481959⟩,
  ⟨4241051,4481676⟩,
  ⟨4240754,4481393⟩,
  ⟨4240457,4481111⟩,
  ⟨4240160,4480828⟩,
  ⟨4239863,4480546⟩,
  ⟨4239567,4480264⟩,
  ⟨4239270,4479982⟩,
  ⟨4238974,4479701⟩,
  ⟨4238678,4479419⟩,
  ⟨4238383,4479138⟩,
  ⟨4238087,4478857⟩,
  ⟨4237792,4478576⟩,
  ⟨4237496,4478295⟩,
  ⟨4237201,4478014⟩,
  ⟨4236907,4477734⟩,
  ⟨4236612,4477453⟩,
  ⟨4236317,4477173⟩,
  ⟨4236023,4476893⟩,
  ⟨4235729,4476613⟩,
  ⟨4235435,4476334⟩,
  ⟨4235141,4476054⟩,
  ⟨4234847,4475775⟩,
  ⟨4234554,4475496⟩,
  ⟨4234261,4475217⟩,
  ⟨4233967,4474938⟩,
  ⟨4233675,4474659⟩,
  ⟨4233382,4474381⟩
]

theorem screenA111900Block01504_01536 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01504 screenA111900Boundary01536 screenA111900Rows01504_01536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 1504 screenA111900Rows01504_01536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows01024_01088 : List CellEndpoint := screenA111900Rows01024_01056++screenA111900Rows01056_01088
theorem screenA111900Block01024_01088 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01024 screenA111900Boundary01088 screenA111900Rows01024_01088 :=
  screenA111900Block01024_01056.append screenA111900Block01056_01088

def screenA111900Rows01088_01152 : List CellEndpoint := screenA111900Rows01088_01120++screenA111900Rows01120_01152
theorem screenA111900Block01088_01152 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01088 screenA111900Boundary01152 screenA111900Rows01088_01152 :=
  screenA111900Block01088_01120.append screenA111900Block01120_01152

def screenA111900Rows01024_01152 : List CellEndpoint := screenA111900Rows01024_01088++screenA111900Rows01088_01152
theorem screenA111900Block01024_01152 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01024 screenA111900Boundary01152 screenA111900Rows01024_01152 :=
  screenA111900Block01024_01088.append screenA111900Block01088_01152

def screenA111900Rows01152_01216 : List CellEndpoint := screenA111900Rows01152_01184++screenA111900Rows01184_01216
theorem screenA111900Block01152_01216 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01152 screenA111900Boundary01216 screenA111900Rows01152_01216 :=
  screenA111900Block01152_01184.append screenA111900Block01184_01216

def screenA111900Rows01216_01280 : List CellEndpoint := screenA111900Rows01216_01248++screenA111900Rows01248_01280
theorem screenA111900Block01216_01280 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01216 screenA111900Boundary01280 screenA111900Rows01216_01280 :=
  screenA111900Block01216_01248.append screenA111900Block01248_01280

def screenA111900Rows01152_01280 : List CellEndpoint := screenA111900Rows01152_01216++screenA111900Rows01216_01280
theorem screenA111900Block01152_01280 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01152 screenA111900Boundary01280 screenA111900Rows01152_01280 :=
  screenA111900Block01152_01216.append screenA111900Block01216_01280

def screenA111900Rows01024_01280 : List CellEndpoint := screenA111900Rows01024_01152++screenA111900Rows01152_01280
theorem screenA111900Block01024_01280 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01024 screenA111900Boundary01280 screenA111900Rows01024_01280 :=
  screenA111900Block01024_01152.append screenA111900Block01152_01280

def screenA111900Rows01280_01344 : List CellEndpoint := screenA111900Rows01280_01312++screenA111900Rows01312_01344
theorem screenA111900Block01280_01344 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01280 screenA111900Boundary01344 screenA111900Rows01280_01344 :=
  screenA111900Block01280_01312.append screenA111900Block01312_01344

def screenA111900Rows01344_01408 : List CellEndpoint := screenA111900Rows01344_01376++screenA111900Rows01376_01408
theorem screenA111900Block01344_01408 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01344 screenA111900Boundary01408 screenA111900Rows01344_01408 :=
  screenA111900Block01344_01376.append screenA111900Block01376_01408

def screenA111900Rows01280_01408 : List CellEndpoint := screenA111900Rows01280_01344++screenA111900Rows01344_01408
theorem screenA111900Block01280_01408 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01280 screenA111900Boundary01408 screenA111900Rows01280_01408 :=
  screenA111900Block01280_01344.append screenA111900Block01344_01408

def screenA111900Rows01408_01472 : List CellEndpoint := screenA111900Rows01408_01440++screenA111900Rows01440_01472
theorem screenA111900Block01408_01472 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01408 screenA111900Boundary01472 screenA111900Rows01408_01472 :=
  screenA111900Block01408_01440.append screenA111900Block01440_01472

def screenA111900Rows01472_01536 : List CellEndpoint := screenA111900Rows01472_01504++screenA111900Rows01504_01536
theorem screenA111900Block01472_01536 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01472 screenA111900Boundary01536 screenA111900Rows01472_01536 :=
  screenA111900Block01472_01504.append screenA111900Block01504_01536

def screenA111900Rows01408_01536 : List CellEndpoint := screenA111900Rows01408_01472++screenA111900Rows01472_01536
theorem screenA111900Block01408_01536 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01408 screenA111900Boundary01536 screenA111900Rows01408_01536 :=
  screenA111900Block01408_01472.append screenA111900Block01472_01536

def screenA111900Rows01280_01536 : List CellEndpoint := screenA111900Rows01280_01408++screenA111900Rows01408_01536
theorem screenA111900Block01280_01536 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01280 screenA111900Boundary01536 screenA111900Rows01280_01536 :=
  screenA111900Block01280_01408.append screenA111900Block01408_01536

def screenA111900Rows01024_01536 : List CellEndpoint := screenA111900Rows01024_01280++screenA111900Rows01280_01536
theorem screenA111900Block01024_01536 : GridCertificateBlock screenA111900Parameters screenA111900Boundary01024 screenA111900Boundary01536 screenA111900Rows01024_01536 :=
  screenA111900Block01024_01280.append screenA111900Block01280_01536

end V8.RealModel.ScreenGrid
