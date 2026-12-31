import V8Math.ScreenA387000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA387000Rows02048_02080 : List CellEndpoint := [
  ⟨4397152,4630242⟩,
  ⟨4396940,4630040⟩,
  ⟨4396728,4629838⟩,
  ⟨4396517,4629636⟩,
  ⟨4396305,4629434⟩,
  ⟨4396094,4629232⟩,
  ⟨4395882,4629031⟩,
  ⟨4395671,4628829⟩,
  ⟨4395460,4628628⟩,
  ⟨4395248,4628426⟩,
  ⟨4395037,4628225⟩,
  ⟨4394826,4628024⟩,
  ⟨4394616,4627822⟩,
  ⟨4394405,4627621⟩,
  ⟨4394194,4627420⟩,
  ⟨4393984,4627219⟩,
  ⟨4393773,4627019⟩,
  ⟨4393563,4626818⟩,
  ⟨4393352,4626617⟩,
  ⟨4393142,4626417⟩,
  ⟨4392932,4626216⟩,
  ⟨4392722,4626016⟩,
  ⟨4392512,4625816⟩,
  ⟨4392302,4625615⟩,
  ⟨4392092,4625415⟩,
  ⟨4391883,4625215⟩,
  ⟨4391673,4625015⟩,
  ⟨4391464,4624816⟩,
  ⟨4391254,4624616⟩,
  ⟨4391045,4624416⟩,
  ⟨4390836,4624217⟩,
  ⟨4390627,4624017⟩
]

theorem screenA387000Block02048_02080 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02048 screenA387000Boundary02080 screenA387000Rows02048_02080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 2048 screenA387000Rows02048_02080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows02080_02112 : List CellEndpoint := [
  ⟨4390418,4623818⟩,
  ⟨4390209,4623618⟩,
  ⟨4390000,4623419⟩,
  ⟨4389791,4623220⟩,
  ⟨4389583,4623021⟩,
  ⟨4389374,4622822⟩,
  ⟨4389166,4622623⟩,
  ⟨4388957,4622424⟩,
  ⟨4388749,4622226⟩,
  ⟨4388541,4622027⟩,
  ⟨4388333,4621829⟩,
  ⟨4388125,4621630⟩,
  ⟨4387917,4621432⟩,
  ⟨4387709,4621234⟩,
  ⟨4387501,4621035⟩,
  ⟨4387293,4620837⟩,
  ⟨4387086,4620639⟩,
  ⟨4386878,4620441⟩,
  ⟨4386671,4620244⟩,
  ⟨4386464,4620046⟩,
  ⟨4386256,4619848⟩,
  ⟨4386049,4619651⟩,
  ⟨4385842,4619453⟩,
  ⟨4385635,4619256⟩,
  ⟨4385429,4619059⟩,
  ⟨4385222,4618861⟩,
  ⟨4385015,4618664⟩,
  ⟨4384808,4618467⟩,
  ⟨4384602,4618270⟩,
  ⟨4384396,4618073⟩,
  ⟨4384189,4617876⟩,
  ⟨4383983,4617680⟩
]

theorem screenA387000Block02080_02112 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02080 screenA387000Boundary02112 screenA387000Rows02080_02112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 2080 screenA387000Rows02080_02112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows02112_02144 : List CellEndpoint := [
  ⟨4383777,4617483⟩,
  ⟨4383571,4617287⟩,
  ⟨4383365,4617090⟩,
  ⟨4383159,4616894⟩,
  ⟨4382953,4616698⟩,
  ⟨4382748,4616501⟩,
  ⟨4382542,4616305⟩,
  ⟨4382336,4616109⟩,
  ⟨4382131,4615913⟩,
  ⟨4381926,4615717⟩,
  ⟨4381720,4615522⟩,
  ⟨4381515,4615326⟩,
  ⟨4381310,4615130⟩,
  ⟨4381105,4614935⟩,
  ⟨4380900,4614739⟩,
  ⟨4380695,4614544⟩,
  ⟨4380491,4614349⟩,
  ⟨4380286,4614154⟩,
  ⟨4380082,4613959⟩,
  ⟨4379877,4613764⟩,
  ⟨4379673,4613569⟩,
  ⟨4379468,4613374⟩,
  ⟨4379264,4613179⟩,
  ⟨4379060,4612984⟩,
  ⟨4378856,4612790⟩,
  ⟨4378652,4612595⟩,
  ⟨4378448,4612401⟩,
  ⟨4378244,4612206⟩,
  ⟨4378041,4612012⟩,
  ⟨4377837,4611818⟩,
  ⟨4377634,4611624⟩,
  ⟨4377430,4611430⟩
]

theorem screenA387000Block02112_02144 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02112 screenA387000Boundary02144 screenA387000Rows02112_02144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 2112 screenA387000Rows02112_02144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows02144_02176 : List CellEndpoint := [
  ⟨4377227,4611236⟩,
  ⟨4377024,4611042⟩,
  ⟨4376821,4610848⟩,
  ⟨4376617,4610655⟩,
  ⟨4376414,4610461⟩,
  ⟨4376212,4610268⟩,
  ⟨4376009,4610074⟩,
  ⟨4375806,4609881⟩,
  ⟨4375603,4609688⟩,
  ⟨4375401,4609494⟩,
  ⟨4375198,4609301⟩,
  ⟨4374996,4609108⟩,
  ⟨4374794,4608915⟩,
  ⟨4374591,4608723⟩,
  ⟨4374389,4608530⟩,
  ⟨4374187,4608337⟩,
  ⟨4373985,4608144⟩,
  ⟨4373783,4607952⟩,
  ⟨4373581,4607759⟩,
  ⟨4373380,4607567⟩,
  ⟨4373178,4607375⟩,
  ⟨4372977,4607183⟩,
  ⟨4372775,4606991⟩,
  ⟨4372574,4606798⟩,
  ⟨4372372,4606607⟩,
  ⟨4372171,4606415⟩,
  ⟨4371970,4606223⟩,
  ⟨4371769,4606031⟩,
  ⟨4371568,4605840⟩,
  ⟨4371367,4605648⟩,
  ⟨4371166,4605456⟩,
  ⟨4370966,4605265⟩
]

theorem screenA387000Block02144_02176 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02144 screenA387000Boundary02176 screenA387000Rows02144_02176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 2144 screenA387000Rows02144_02176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows02176_02208 : List CellEndpoint := [
  ⟨4370765,4605074⟩,
  ⟨4370565,4604883⟩,
  ⟨4370364,4604691⟩,
  ⟨4370164,4604500⟩,
  ⟨4369963,4604309⟩,
  ⟨4369763,4604118⟩,
  ⟨4369563,4603928⟩,
  ⟨4369363,4603737⟩,
  ⟨4369163,4603546⟩,
  ⟨4368963,4603356⟩,
  ⟨4368764,4603165⟩,
  ⟨4368564,4602975⟩,
  ⟨4368364,4602784⟩,
  ⟨4368165,4602594⟩,
  ⟨4367965,4602404⟩,
  ⟨4367766,4602214⟩,
  ⟨4367567,4602024⟩,
  ⟨4367367,4601834⟩,
  ⟨4367168,4601644⟩,
  ⟨4366969,4601454⟩,
  ⟨4366770,4601264⟩,
  ⟨4366571,4601075⟩,
  ⟨4366373,4600885⟩,
  ⟨4366174,4600696⟩,
  ⟨4365975,4600506⟩,
  ⟨4365777,4600317⟩,
  ⟨4365578,4600128⟩,
  ⟨4365380,4599939⟩,
  ⟨4365181,4599750⟩,
  ⟨4364983,4599561⟩,
  ⟨4364785,4599372⟩,
  ⟨4364587,4599183⟩
]

theorem screenA387000Block02176_02208 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02176 screenA387000Boundary02208 screenA387000Rows02176_02208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 2176 screenA387000Rows02176_02208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows02208_02240 : List CellEndpoint := [
  ⟨4364389,4598994⟩,
  ⟨4364191,4598805⟩,
  ⟨4363993,4598617⟩,
  ⟨4363796,4598428⟩,
  ⟨4363598,4598240⟩,
  ⟨4363400,4598051⟩,
  ⟨4363203,4597863⟩,
  ⟨4363006,4597675⟩,
  ⟨4362808,4597487⟩,
  ⟨4362611,4597299⟩,
  ⟨4362414,4597111⟩,
  ⟨4362217,4596923⟩,
  ⟨4362020,4596735⟩,
  ⟨4361823,4596547⟩,
  ⟨4361626,4596360⟩,
  ⟨4361429,4596172⟩,
  ⟨4361232,4595984⟩,
  ⟨4361036,4595797⟩,
  ⟨4360839,4595610⟩,
  ⟨4360643,4595422⟩,
  ⟨4360447,4595235⟩,
  ⟨4360250,4595048⟩,
  ⟨4360054,4594861⟩,
  ⟨4359858,4594674⟩,
  ⟨4359662,4594487⟩,
  ⟨4359466,4594300⟩,
  ⟨4359270,4594113⟩,
  ⟨4359074,4593927⟩,
  ⟨4358878,4593740⟩,
  ⟨4358683,4593554⟩,
  ⟨4358487,4593367⟩,
  ⟨4358292,4593181⟩
]

theorem screenA387000Block02208_02240 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02208 screenA387000Boundary02240 screenA387000Rows02208_02240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 2208 screenA387000Rows02208_02240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows02240_02272 : List CellEndpoint := [
  ⟨4358096,4592995⟩,
  ⟨4357901,4592808⟩,
  ⟨4357706,4592622⟩,
  ⟨4357511,4592436⟩,
  ⟨4357316,4592250⟩,
  ⟨4357121,4592064⟩,
  ⟨4356926,4591878⟩,
  ⟨4356731,4591693⟩,
  ⟨4356536,4591507⟩,
  ⟨4356341,4591321⟩,
  ⟨4356147,4591136⟩,
  ⟨4355952,4590950⟩,
  ⟨4355758,4590765⟩,
  ⟨4355563,4590580⟩,
  ⟨4355369,4590394⟩,
  ⟨4355175,4590209⟩,
  ⟨4354981,4590024⟩,
  ⟨4354786,4589839⟩,
  ⟨4354592,4589654⟩,
  ⟨4354399,4589469⟩,
  ⟨4354205,4589285⟩,
  ⟨4354011,4589100⟩,
  ⟨4353817,4588915⟩,
  ⟨4353624,4588731⟩,
  ⟨4353430,4588546⟩,
  ⟨4353237,4588362⟩,
  ⟨4353043,4588178⟩,
  ⟨4352850,4587993⟩,
  ⟨4352657,4587809⟩,
  ⟨4352464,4587625⟩,
  ⟨4352271,4587441⟩,
  ⟨4352078,4587257⟩
]

theorem screenA387000Block02240_02272 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02240 screenA387000Boundary02272 screenA387000Rows02240_02272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 2240 screenA387000Rows02240_02272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows02272_02304 : List CellEndpoint := [
  ⟨4351885,4587073⟩,
  ⟨4351692,4586889⟩,
  ⟨4351499,4586706⟩,
  ⟨4351306,4586522⟩,
  ⟨4351114,4586338⟩,
  ⟨4350921,4586155⟩,
  ⟨4350729,4585971⟩,
  ⟨4350537,4585788⟩,
  ⟨4350344,4585605⟩,
  ⟨4350152,4585421⟩,
  ⟨4349960,4585238⟩,
  ⟨4349768,4585055⟩,
  ⟨4349576,4584872⟩,
  ⟨4349384,4584689⟩,
  ⟨4349192,4584506⟩,
  ⟨4349000,4584324⟩,
  ⟨4348809,4584141⟩,
  ⟨4348617,4583958⟩,
  ⟨4348425,4583776⟩,
  ⟨4348234,4583593⟩,
  ⟨4348043,4583411⟩,
  ⟨4347851,4583229⟩,
  ⟨4347660,4583046⟩,
  ⟨4347469,4582864⟩,
  ⟨4347278,4582682⟩,
  ⟨4347087,4582500⟩,
  ⟨4346896,4582318⟩,
  ⟨4346705,4582136⟩,
  ⟨4346514,4581954⟩,
  ⟨4346324,4581772⟩,
  ⟨4346133,4581591⟩,
  ⟨4345942,4581409⟩
]

theorem screenA387000Block02272_02304 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02272 screenA387000Boundary02304 screenA387000Rows02272_02304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 2272 screenA387000Rows02272_02304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows02304_02336 : List CellEndpoint := [
  ⟨4345752,4581228⟩,
  ⟨4345562,4581046⟩,
  ⟨4345371,4580865⟩,
  ⟨4345181,4580683⟩,
  ⟨4344991,4580502⟩,
  ⟨4344801,4580321⟩,
  ⟨4344611,4580140⟩,
  ⟨4344421,4579959⟩,
  ⟨4344231,4579778⟩,
  ⟨4344041,4579597⟩,
  ⟨4343851,4579416⟩,
  ⟨4343662,4579235⟩,
  ⟨4343472,4579055⟩,
  ⟨4343283,4578874⟩,
  ⟨4343093,4578693⟩,
  ⟨4342904,4578513⟩,
  ⟨4342715,4578333⟩,
  ⟨4342525,4578152⟩,
  ⟨4342336,4577972⟩,
  ⟨4342147,4577792⟩,
  ⟨4341958,4577612⟩,
  ⟨4341769,4577432⟩,
  ⟨4341580,4577252⟩,
  ⟨4341392,4577072⟩,
  ⟨4341203,4576892⟩,
  ⟨4341014,4576712⟩,
  ⟨4340826,4576533⟩,
  ⟨4340637,4576353⟩,
  ⟨4340449,4576173⟩,
  ⟨4340261,4575994⟩,
  ⟨4340072,4575814⟩,
  ⟨4339884,4575635⟩
]

theorem screenA387000Block02304_02336 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02304 screenA387000Boundary02336 screenA387000Rows02304_02336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 2304 screenA387000Rows02304_02336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows02336_02368 : List CellEndpoint := [
  ⟨4339696,4575456⟩,
  ⟨4339508,4575277⟩,
  ⟨4339320,4575098⟩,
  ⟨4339132,4574919⟩,
  ⟨4338944,4574740⟩,
  ⟨4338757,4574561⟩,
  ⟨4338569,4574382⟩,
  ⟨4338381,4574203⟩,
  ⟨4338194,4574024⟩,
  ⟨4338006,4573846⟩,
  ⟨4337819,4573667⟩,
  ⟨4337632,4573489⟩,
  ⟨4337444,4573310⟩,
  ⟨4337257,4573132⟩,
  ⟨4337070,4572954⟩,
  ⟨4336883,4572775⟩,
  ⟨4336696,4572597⟩,
  ⟨4336509,4572419⟩,
  ⟨4336323,4572241⟩,
  ⟨4336136,4572063⟩,
  ⟨4335949,4571885⟩,
  ⟨4335763,4571707⟩,
  ⟨4335576,4571530⟩,
  ⟨4335390,4571352⟩,
  ⟨4335203,4571174⟩,
  ⟨4335017,4570997⟩,
  ⟨4334831,4570819⟩,
  ⟨4334645,4570642⟩,
  ⟨4334458,4570465⟩,
  ⟨4334272,4570287⟩,
  ⟨4334086,4570110⟩,
  ⟨4333901,4569933⟩
]

theorem screenA387000Block02336_02368 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02336 screenA387000Boundary02368 screenA387000Rows02336_02368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 2336 screenA387000Rows02336_02368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows02368_02400 : List CellEndpoint := [
  ⟨4333715,4569756⟩,
  ⟨4333529,4569579⟩,
  ⟨4333343,4569402⟩,
  ⟨4333158,4569225⟩,
  ⟨4332972,4569049⟩,
  ⟨4332787,4568872⟩,
  ⟨4332602,4568695⟩,
  ⟨4332416,4568519⟩,
  ⟨4332231,4568342⟩,
  ⟨4332046,4568166⟩,
  ⟨4331861,4567989⟩,
  ⟨4331676,4567813⟩,
  ⟨4331491,4567637⟩,
  ⟨4331306,4567461⟩,
  ⟨4331121,4567285⟩,
  ⟨4330936,4567109⟩,
  ⟨4330752,4566933⟩,
  ⟨4330567,4566757⟩,
  ⟨4330383,4566581⟩,
  ⟨4330198,4566405⟩,
  ⟨4330014,4566230⟩,
  ⟨4329829,4566054⟩,
  ⟨4329645,4565878⟩,
  ⟨4329461,4565703⟩,
  ⟨4329277,4565527⟩,
  ⟨4329093,4565352⟩,
  ⟨4328909,4565177⟩,
  ⟨4328725,4565002⟩,
  ⟨4328541,4564826⟩,
  ⟨4328357,4564651⟩,
  ⟨4328174,4564476⟩,
  ⟨4327990,4564301⟩
]

theorem screenA387000Block02368_02400 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02368 screenA387000Boundary02400 screenA387000Rows02368_02400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 2368 screenA387000Rows02368_02400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows02400_02432 : List CellEndpoint := [
  ⟨4327806,4564127⟩,
  ⟨4327623,4563952⟩,
  ⟨4327440,4563777⟩,
  ⟨4327256,4563602⟩,
  ⟨4327073,4563428⟩,
  ⟨4326890,4563253⟩,
  ⟨4326707,4563079⟩,
  ⟨4326524,4562904⟩,
  ⟨4326341,4562730⟩,
  ⟨4326158,4562556⟩,
  ⟨4325975,4562381⟩,
  ⟨4325792,4562207⟩,
  ⟨4325609,4562033⟩,
  ⟨4325427,4561859⟩,
  ⟨4325244,4561685⟩,
  ⟨4325062,4561511⟩,
  ⟨4324879,4561337⟩,
  ⟨4324697,4561164⟩,
  ⟨4324514,4560990⟩,
  ⟨4324332,4560816⟩,
  ⟨4324150,4560643⟩,
  ⟨4323968,4560469⟩,
  ⟨4323786,4560296⟩,
  ⟨4323604,4560122⟩,
  ⟨4323422,4559949⟩,
  ⟨4323240,4559776⟩,
  ⟨4323058,4559603⟩,
  ⟨4322877,4559430⟩,
  ⟨4322695,4559257⟩,
  ⟨4322513,4559084⟩,
  ⟨4322332,4558911⟩,
  ⟨4322151,4558738⟩
]

theorem screenA387000Block02400_02432 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02400 screenA387000Boundary02432 screenA387000Rows02400_02432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 2400 screenA387000Rows02400_02432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows02432_02464 : List CellEndpoint := [
  ⟨4321969,4558565⟩,
  ⟨4321788,4558392⟩,
  ⟨4321607,4558220⟩,
  ⟨4321425,4558047⟩,
  ⟨4321244,4557875⟩,
  ⟨4321063,4557702⟩,
  ⟨4320882,4557530⟩,
  ⟨4320702,4557358⟩,
  ⟨4320521,4557185⟩,
  ⟨4320340,4557013⟩,
  ⟨4320159,4556841⟩,
  ⟨4319979,4556669⟩,
  ⟨4319798,4556497⟩,
  ⟨4319618,4556325⟩,
  ⟨4319437,4556153⟩,
  ⟨4319257,4555981⟩,
  ⟨4319077,4555810⟩,
  ⟨4318896,4555638⟩,
  ⟨4318716,4555466⟩,
  ⟨4318536,4555295⟩,
  ⟨4318356,4555123⟩,
  ⟨4318176,4554952⟩,
  ⟨4317996,4554780⟩,
  ⟨4317816,4554609⟩,
  ⟨4317637,4554438⟩,
  ⟨4317457,4554267⟩,
  ⟨4317277,4554096⟩,
  ⟨4317098,4553925⟩,
  ⟨4316918,4553754⟩,
  ⟨4316739,4553583⟩,
  ⟨4316560,4553412⟩,
  ⟨4316380,4553241⟩
]

theorem screenA387000Block02432_02464 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02432 screenA387000Boundary02464 screenA387000Rows02432_02464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 2432 screenA387000Rows02432_02464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows02464_02496 : List CellEndpoint := [
  ⟨4316201,4553070⟩,
  ⟨4316022,4552900⟩,
  ⟨4315843,4552729⟩,
  ⟨4315664,4552559⟩,
  ⟨4315485,4552388⟩,
  ⟨4315306,4552218⟩,
  ⟨4315127,4552047⟩,
  ⟨4314948,4551877⟩,
  ⟨4314770,4551707⟩,
  ⟨4314591,4551537⟩,
  ⟨4314412,4551367⟩,
  ⟨4314234,4551197⟩,
  ⟨4314055,4551027⟩,
  ⟨4313877,4550857⟩,
  ⟨4313699,4550687⟩,
  ⟨4313521,4550517⟩,
  ⟨4313342,4550347⟩,
  ⟨4313164,4550178⟩,
  ⟨4312986,4550008⟩,
  ⟨4312808,4549839⟩,
  ⟨4312630,4549669⟩,
  ⟨4312452,4549500⟩,
  ⟨4312275,4549330⟩,
  ⟨4312097,4549161⟩,
  ⟨4311919,4548992⟩,
  ⟨4311742,4548823⟩,
  ⟨4311564,4548654⟩,
  ⟨4311387,4548485⟩,
  ⟨4311209,4548316⟩,
  ⟨4311032,4548147⟩,
  ⟨4310855,4547978⟩,
  ⟨4310677,4547809⟩
]

theorem screenA387000Block02464_02496 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02464 screenA387000Boundary02496 screenA387000Rows02464_02496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 2464 screenA387000Rows02464_02496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows02496_02528 : List CellEndpoint := [
  ⟨4310500,4547640⟩,
  ⟨4310323,4547472⟩,
  ⟨4310146,4547303⟩,
  ⟨4309969,4547135⟩,
  ⟨4309792,4546966⟩,
  ⟨4309616,4546798⟩,
  ⟨4309439,4546629⟩,
  ⟨4309262,4546461⟩,
  ⟨4309086,4546293⟩,
  ⟨4308909,4546125⟩,
  ⟨4308732,4545957⟩,
  ⟨4308556,4545789⟩,
  ⟨4308380,4545621⟩,
  ⟨4308203,4545453⟩,
  ⟨4308027,4545285⟩,
  ⟨4307851,4545117⟩,
  ⟨4307675,4544949⟩,
  ⟨4307499,4544782⟩,
  ⟨4307323,4544614⟩,
  ⟨4307147,4544447⟩,
  ⟨4306971,4544279⟩,
  ⟨4306795,4544112⟩,
  ⟨4306619,4543944⟩,
  ⟨4306444,4543777⟩,
  ⟨4306268,4543610⟩,
  ⟨4306093,4543443⟩,
  ⟨4305917,4543275⟩,
  ⟨4305742,4543108⟩,
  ⟨4305566,4542941⟩,
  ⟨4305391,4542774⟩,
  ⟨4305216,4542607⟩,
  ⟨4305041,4542441⟩
]

theorem screenA387000Block02496_02528 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02496 screenA387000Boundary02528 screenA387000Rows02496_02528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 2496 screenA387000Rows02496_02528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows02528_02560 : List CellEndpoint := [
  ⟨4304866,4542274⟩,
  ⟨4304690,4542107⟩,
  ⟨4304516,4541941⟩,
  ⟨4304341,4541774⟩,
  ⟨4304166,4541607⟩,
  ⟨4303991,4541441⟩,
  ⟨4303816,4541275⟩,
  ⟨4303642,4541108⟩,
  ⟨4303467,4540942⟩,
  ⟨4303292,4540776⟩,
  ⟨4303118,4540610⟩,
  ⟨4302943,4540443⟩,
  ⟨4302769,4540277⟩,
  ⟨4302595,4540111⟩,
  ⟨4302421,4539946⟩,
  ⟨4302246,4539780⟩,
  ⟨4302072,4539614⟩,
  ⟨4301898,4539448⟩,
  ⟨4301724,4539282⟩,
  ⟨4301550,4539117⟩,
  ⟨4301376,4538951⟩,
  ⟨4301203,4538786⟩,
  ⟨4301029,4538620⟩,
  ⟨4300855,4538455⟩,
  ⟨4300682,4538290⟩,
  ⟨4300508,4538124⟩,
  ⟨4300335,4537959⟩,
  ⟨4300161,4537794⟩,
  ⟨4299988,4537629⟩,
  ⟨4299814,4537464⟩,
  ⟨4299641,4537299⟩,
  ⟨4299468,4537134⟩
]

theorem screenA387000Block02528_02560 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02528 screenA387000Boundary02560 screenA387000Rows02528_02560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 2528 screenA387000Rows02528_02560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows02048_02112 : List CellEndpoint := screenA387000Rows02048_02080++screenA387000Rows02080_02112
theorem screenA387000Block02048_02112 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02048 screenA387000Boundary02112 screenA387000Rows02048_02112 :=
  screenA387000Block02048_02080.append screenA387000Block02080_02112

def screenA387000Rows02112_02176 : List CellEndpoint := screenA387000Rows02112_02144++screenA387000Rows02144_02176
theorem screenA387000Block02112_02176 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02112 screenA387000Boundary02176 screenA387000Rows02112_02176 :=
  screenA387000Block02112_02144.append screenA387000Block02144_02176

def screenA387000Rows02048_02176 : List CellEndpoint := screenA387000Rows02048_02112++screenA387000Rows02112_02176
theorem screenA387000Block02048_02176 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02048 screenA387000Boundary02176 screenA387000Rows02048_02176 :=
  screenA387000Block02048_02112.append screenA387000Block02112_02176

def screenA387000Rows02176_02240 : List CellEndpoint := screenA387000Rows02176_02208++screenA387000Rows02208_02240
theorem screenA387000Block02176_02240 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02176 screenA387000Boundary02240 screenA387000Rows02176_02240 :=
  screenA387000Block02176_02208.append screenA387000Block02208_02240

def screenA387000Rows02240_02304 : List CellEndpoint := screenA387000Rows02240_02272++screenA387000Rows02272_02304
theorem screenA387000Block02240_02304 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02240 screenA387000Boundary02304 screenA387000Rows02240_02304 :=
  screenA387000Block02240_02272.append screenA387000Block02272_02304

def screenA387000Rows02176_02304 : List CellEndpoint := screenA387000Rows02176_02240++screenA387000Rows02240_02304
theorem screenA387000Block02176_02304 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02176 screenA387000Boundary02304 screenA387000Rows02176_02304 :=
  screenA387000Block02176_02240.append screenA387000Block02240_02304

def screenA387000Rows02048_02304 : List CellEndpoint := screenA387000Rows02048_02176++screenA387000Rows02176_02304
theorem screenA387000Block02048_02304 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02048 screenA387000Boundary02304 screenA387000Rows02048_02304 :=
  screenA387000Block02048_02176.append screenA387000Block02176_02304

def screenA387000Rows02304_02368 : List CellEndpoint := screenA387000Rows02304_02336++screenA387000Rows02336_02368
theorem screenA387000Block02304_02368 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02304 screenA387000Boundary02368 screenA387000Rows02304_02368 :=
  screenA387000Block02304_02336.append screenA387000Block02336_02368

def screenA387000Rows02368_02432 : List CellEndpoint := screenA387000Rows02368_02400++screenA387000Rows02400_02432
theorem screenA387000Block02368_02432 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02368 screenA387000Boundary02432 screenA387000Rows02368_02432 :=
  screenA387000Block02368_02400.append screenA387000Block02400_02432

def screenA387000Rows02304_02432 : List CellEndpoint := screenA387000Rows02304_02368++screenA387000Rows02368_02432
theorem screenA387000Block02304_02432 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02304 screenA387000Boundary02432 screenA387000Rows02304_02432 :=
  screenA387000Block02304_02368.append screenA387000Block02368_02432

def screenA387000Rows02432_02496 : List CellEndpoint := screenA387000Rows02432_02464++screenA387000Rows02464_02496
theorem screenA387000Block02432_02496 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02432 screenA387000Boundary02496 screenA387000Rows02432_02496 :=
  screenA387000Block02432_02464.append screenA387000Block02464_02496

def screenA387000Rows02496_02560 : List CellEndpoint := screenA387000Rows02496_02528++screenA387000Rows02528_02560
theorem screenA387000Block02496_02560 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02496 screenA387000Boundary02560 screenA387000Rows02496_02560 :=
  screenA387000Block02496_02528.append screenA387000Block02528_02560

def screenA387000Rows02432_02560 : List CellEndpoint := screenA387000Rows02432_02496++screenA387000Rows02496_02560
theorem screenA387000Block02432_02560 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02432 screenA387000Boundary02560 screenA387000Rows02432_02560 :=
  screenA387000Block02432_02496.append screenA387000Block02496_02560

def screenA387000Rows02304_02560 : List CellEndpoint := screenA387000Rows02304_02432++screenA387000Rows02432_02560
theorem screenA387000Block02304_02560 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02304 screenA387000Boundary02560 screenA387000Rows02304_02560 :=
  screenA387000Block02304_02432.append screenA387000Block02432_02560

def screenA387000Rows02048_02560 : List CellEndpoint := screenA387000Rows02048_02304++screenA387000Rows02304_02560
theorem screenA387000Block02048_02560 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02048 screenA387000Boundary02560 screenA387000Rows02048_02560 :=
  screenA387000Block02048_02304.append screenA387000Block02304_02560

end V8.RealModel.ScreenGrid
