import V8Math.ScreenA165100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA165100Rows01024_01056 : List CellEndpoint := [
  ⟨4501335,4729882⟩,
  ⟨4500920,4729486⟩,
  ⟨4500506,4729090⟩,
  ⟨4500092,4728694⟩,
  ⟨4499679,4728299⟩,
  ⟨4499266,4727904⟩,
  ⟨4498853,4727509⟩,
  ⟨4498441,4727115⟩,
  ⟨4498029,4726721⟩,
  ⟨4497618,4726328⟩,
  ⟨4497206,4725934⟩,
  ⟨4496796,4725542⟩,
  ⟨4496385,4725149⟩,
  ⟨4495975,4724757⟩,
  ⟨4495565,4724365⟩,
  ⟨4495156,4723974⟩,
  ⟨4494747,4723583⟩,
  ⟨4494338,4723192⟩,
  ⟨4493930,4722802⟩,
  ⟨4493522,4722412⟩,
  ⟨4493114,4722022⟩,
  ⟨4492707,4721633⟩,
  ⟨4492300,4721244⟩,
  ⟨4491894,4720855⟩,
  ⟨4491488,4720467⟩,
  ⟨4491082,4720079⟩,
  ⟨4490676,4719691⟩,
  ⟨4490271,4719304⟩,
  ⟨4489866,4718917⟩,
  ⟨4489462,4718530⟩,
  ⟨4489058,4718144⟩,
  ⟨4488654,4717758⟩
]

theorem screenA165100Block01024_01056 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01024 screenA165100Boundary01056 screenA165100Rows01024_01056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 1024 screenA165100Rows01024_01056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows01056_01088 : List CellEndpoint := [
  ⟨4488251,4717372⟩,
  ⟨4487848,4716987⟩,
  ⟨4487445,4716602⟩,
  ⟨4487043,4716217⟩,
  ⟨4486641,4715833⟩,
  ⟨4486239,4715449⟩,
  ⟨4485838,4715065⟩,
  ⟨4485437,4714682⟩,
  ⟨4485037,4714299⟩,
  ⟨4484636,4713917⟩,
  ⟨4484236,4713534⟩,
  ⟨4483837,4713152⟩,
  ⟨4483438,4712771⟩,
  ⟨4483039,4712389⟩,
  ⟨4482640,4712008⟩,
  ⟨4482242,4711628⟩,
  ⟨4481844,4711248⟩,
  ⟨4481447,4710868⟩,
  ⟨4481049,4710488⟩,
  ⟨4480653,4710109⟩,
  ⟨4480256,4709729⟩,
  ⟨4479860,4709351⟩,
  ⟨4479464,4708972⟩,
  ⟨4479069,4708594⟩,
  ⟨4478673,4708217⟩,
  ⟨4478279,4707839⟩,
  ⟨4477884,4707462⟩,
  ⟨4477490,4707085⟩,
  ⟨4477096,4706709⟩,
  ⟨4476703,4706333⟩,
  ⟨4476309,4705957⟩,
  ⟨4475916,4705582⟩
]

theorem screenA165100Block01056_01088 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01056 screenA165100Boundary01088 screenA165100Rows01056_01088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 1056 screenA165100Rows01056_01088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows01088_01120 : List CellEndpoint := [
  ⟨4475524,4705206⟩,
  ⟨4475132,4704832⟩,
  ⟨4474740,4704457⟩,
  ⟨4474348,4704083⟩,
  ⟨4473957,4703709⟩,
  ⟨4473566,4703335⟩,
  ⟨4473176,4702962⟩,
  ⟨4472785,4702589⟩,
  ⟨4472396,4702216⟩,
  ⟨4472006,4701844⟩,
  ⟨4471617,4701472⟩,
  ⟨4471228,4701100⟩,
  ⟨4470839,4700729⟩,
  ⟨4470451,4700358⟩,
  ⟨4470063,4699987⟩,
  ⟨4469675,4699617⟩,
  ⟨4469288,4699246⟩,
  ⟨4468901,4698877⟩,
  ⟨4468514,4698507⟩,
  ⟨4468128,4698138⟩,
  ⟨4467742,4697769⟩,
  ⟨4467356,4697400⟩,
  ⟨4466971,4697032⟩,
  ⟨4466586,4696664⟩,
  ⟨4466201,4696296⟩,
  ⟨4465816,4695929⟩,
  ⟨4465432,4695562⟩,
  ⟨4465048,4695195⟩,
  ⟨4464665,4694828⟩,
  ⟨4464281,4694462⟩,
  ⟨4463899,4694096⟩,
  ⟨4463516,4693731⟩
]

theorem screenA165100Block01088_01120 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01088 screenA165100Boundary01120 screenA165100Rows01088_01120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 1088 screenA165100Rows01088_01120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows01120_01152 : List CellEndpoint := [
  ⟨4463134,4693365⟩,
  ⟨4462752,4693000⟩,
  ⟨4462370,4692636⟩,
  ⟨4461989,4692271⟩,
  ⟨4461608,4691907⟩,
  ⟨4461227,4691543⟩,
  ⟨4460846,4691180⟩,
  ⟨4460466,4690817⟩,
  ⟨4460087,4690454⟩,
  ⟨4459707,4690091⟩,
  ⟨4459328,4689729⟩,
  ⟨4458949,4689367⟩,
  ⟨4458570,4689005⟩,
  ⟨4458192,4688644⟩,
  ⟨4457814,4688283⟩,
  ⟨4457436,4687922⟩,
  ⟨4457059,4687561⟩,
  ⟨4456682,4687201⟩,
  ⟨4456305,4686841⟩,
  ⟨4455929,4686481⟩,
  ⟨4455553,4686122⟩,
  ⟨4455177,4685763⟩,
  ⟨4454801,4685404⟩,
  ⟨4454426,4685045⟩,
  ⟨4454051,4684687⟩,
  ⟨4453676,4684329⟩,
  ⟨4453302,4683971⟩,
  ⟨4452928,4683614⟩,
  ⟨4452554,4683257⟩,
  ⟨4452181,4682900⟩,
  ⟨4451807,4682544⟩,
  ⟨4451434,4682187⟩
]

theorem screenA165100Block01120_01152 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01120 screenA165100Boundary01152 screenA165100Rows01120_01152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 1120 screenA165100Rows01120_01152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows01152_01184 : List CellEndpoint := [
  ⟨4451062,4681831⟩,
  ⟨4450690,4681476⟩,
  ⟨4450318,4681120⟩,
  ⟨4449946,4680765⟩,
  ⟨4449574,4680411⟩,
  ⟨4449203,4680056⟩,
  ⟨4448832,4679702⟩,
  ⟨4448462,4679348⟩,
  ⟨4448092,4678994⟩,
  ⟨4447722,4678641⟩,
  ⟨4447352,4678287⟩,
  ⟨4446983,4677935⟩,
  ⟨4446614,4677582⟩,
  ⟨4446245,4677230⟩,
  ⟨4445876,4676878⟩,
  ⟨4445508,4676526⟩,
  ⟨4445140,4676175⟩,
  ⟨4444772,4675823⟩,
  ⟨4444405,4675472⟩,
  ⟨4444038,4675122⟩,
  ⟨4443671,4674771⟩,
  ⟨4443305,4674421⟩,
  ⟨4442938,4674072⟩,
  ⟨4442572,4673722⟩,
  ⟨4442207,4673373⟩,
  ⟨4441841,4673024⟩,
  ⟨4441476,4672675⟩,
  ⟨4441111,4672327⟩,
  ⟨4440747,4671978⟩,
  ⟨4440383,4671630⟩,
  ⟨4440019,4671283⟩,
  ⟨4439655,4670935⟩
]

theorem screenA165100Block01152_01184 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01152 screenA165100Boundary01184 screenA165100Rows01152_01184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 1152 screenA165100Rows01152_01184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows01184_01216 : List CellEndpoint := [
  ⟨4439292,4670588⟩,
  ⟨4438928,4670241⟩,
  ⟨4438566,4669895⟩,
  ⟨4438203,4669549⟩,
  ⟨4437841,4669203⟩,
  ⟨4437479,4668857⟩,
  ⟨4437117,4668511⟩,
  ⟨4436756,4668166⟩,
  ⟨4436394,4667821⟩,
  ⟨4436033,4667476⟩,
  ⟨4435673,4667132⟩,
  ⟨4435312,4666788⟩,
  ⟨4434952,4666444⟩,
  ⟨4434592,4666100⟩,
  ⟨4434233,4665757⟩,
  ⟨4433874,4665414⟩,
  ⟨4433515,4665071⟩,
  ⟨4433156,4664728⟩,
  ⟨4432797,4664386⟩,
  ⟨4432439,4664044⟩,
  ⟨4432081,4663702⟩,
  ⟨4431724,4663361⟩,
  ⟨4431366,4663019⟩,
  ⟨4431009,4662678⟩,
  ⟨4430652,4662338⟩,
  ⟨4430296,4661997⟩,
  ⟨4429940,4661657⟩,
  ⟨4429584,4661317⟩,
  ⟨4429228,4660977⟩,
  ⟨4428872,4660638⟩,
  ⟨4428517,4660299⟩,
  ⟨4428162,4659960⟩
]

theorem screenA165100Block01184_01216 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01184 screenA165100Boundary01216 screenA165100Rows01184_01216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 1184 screenA165100Rows01184_01216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows01216_01248 : List CellEndpoint := [
  ⟨4427807,4659621⟩,
  ⟨4427453,4659283⟩,
  ⟨4427099,4658944⟩,
  ⟨4426745,4658606⟩,
  ⟨4426391,4658269⟩,
  ⟨4426038,4657931⟩,
  ⟨4425685,4657594⟩,
  ⟨4425332,4657257⟩,
  ⟨4424979,4656921⟩,
  ⟨4424627,4656584⟩,
  ⟨4424275,4656248⟩,
  ⟨4423923,4655912⟩,
  ⟨4423572,4655576⟩,
  ⟨4423220,4655241⟩,
  ⟨4422869,4654906⟩,
  ⟨4422519,4654571⟩,
  ⟨4422168,4654236⟩,
  ⟨4421818,4653902⟩,
  ⟨4421468,4653568⟩,
  ⟨4421118,4653234⟩,
  ⟨4420769,4652900⟩,
  ⟨4420419,4652567⟩,
  ⟨4420071,4652234⟩,
  ⟨4419722,4651901⟩,
  ⟨4419373,4651568⟩,
  ⟨4419025,4651236⟩,
  ⟨4418677,4650903⟩,
  ⟨4418330,4650571⟩,
  ⟨4417982,4650240⟩,
  ⟨4417635,4649908⟩,
  ⟨4417288,4649577⟩,
  ⟨4416941,4649246⟩
]

theorem screenA165100Block01216_01248 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01216 screenA165100Boundary01248 screenA165100Rows01216_01248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 1216 screenA165100Rows01216_01248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows01248_01280 : List CellEndpoint := [
  ⟨4416595,4648916⟩,
  ⟨4416249,4648585⟩,
  ⟨4415903,4648255⟩,
  ⟨4415557,4647925⟩,
  ⟨4415212,4647595⟩,
  ⟨4414867,4647266⟩,
  ⟨4414522,4646936⟩,
  ⟨4414177,4646607⟩,
  ⟨4413833,4646279⟩,
  ⟨4413489,4645950⟩,
  ⟨4413145,4645622⟩,
  ⟨4412801,4645294⟩,
  ⟨4412458,4644966⟩,
  ⟨4412115,4644638⟩,
  ⟨4411772,4644311⟩,
  ⟨4411429,4643984⟩,
  ⟨4411087,4643657⟩,
  ⟨4410744,4643330⟩,
  ⟨4410402,4643004⟩,
  ⟨4410061,4642678⟩,
  ⟨4409719,4642352⟩,
  ⟨4409378,4642026⟩,
  ⟨4409037,4641701⟩,
  ⟨4408696,4641376⟩,
  ⟨4408356,4641051⟩,
  ⟨4408016,4640726⟩,
  ⟨4407676,4640401⟩,
  ⟨4407336,4640077⟩,
  ⟨4406997,4639753⟩,
  ⟨4406657,4639429⟩,
  ⟨4406318,4639106⟩,
  ⟨4405980,4638782⟩
]

theorem screenA165100Block01248_01280 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01248 screenA165100Boundary01280 screenA165100Rows01248_01280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 1248 screenA165100Rows01248_01280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows01280_01312 : List CellEndpoint := [
  ⟨4405641,4638459⟩,
  ⟨4405303,4638136⟩,
  ⟨4404965,4637814⟩,
  ⟨4404627,4637491⟩,
  ⟨4404289,4637169⟩,
  ⟨4403952,4636847⟩,
  ⟨4403615,4636525⟩,
  ⟨4403278,4636204⟩,
  ⟨4402942,4635883⟩,
  ⟨4402605,4635562⟩,
  ⟨4402269,4635241⟩,
  ⟨4401933,4634920⟩,
  ⟨4401597,4634600⟩,
  ⟨4401262,4634280⟩,
  ⟨4400927,4633960⟩,
  ⟨4400592,4633640⟩,
  ⟨4400257,4633321⟩,
  ⟨4399923,4633001⟩,
  ⟨4399588,4632682⟩,
  ⟨4399254,4632364⟩,
  ⟨4398921,4632045⟩,
  ⟨4398587,4631727⟩,
  ⟨4398254,4631409⟩,
  ⟨4397921,4631091⟩,
  ⟨4397588,4630773⟩,
  ⟨4397255,4630456⟩,
  ⟨4396923,4630139⟩,
  ⟨4396591,4629822⟩,
  ⟨4396259,4629505⟩,
  ⟨4395927,4629188⟩,
  ⟨4395596,4628872⟩,
  ⟨4395264,4628556⟩
]

theorem screenA165100Block01280_01312 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01280 screenA165100Boundary01312 screenA165100Rows01280_01312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 1280 screenA165100Rows01280_01312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows01312_01344 : List CellEndpoint := [
  ⟨4394933,4628240⟩,
  ⟨4394603,4627924⟩,
  ⟨4394272,4627609⟩,
  ⟨4393942,4627294⟩,
  ⟨4393612,4626979⟩,
  ⟨4393282,4626664⟩,
  ⟨4392952,4626349⟩,
  ⟨4392623,4626035⟩,
  ⟨4392294,4625721⟩,
  ⟨4391965,4625407⟩,
  ⟨4391636,4625093⟩,
  ⟨4391307,4624780⟩,
  ⟨4390979,4624467⟩,
  ⟨4390651,4624154⟩,
  ⟨4390323,4623841⟩,
  ⟨4389996,4623528⟩,
  ⟨4389668,4623216⟩,
  ⟨4389341,4622904⟩,
  ⟨4389014,4622592⟩,
  ⟨4388687,4622280⟩,
  ⟨4388361,4621969⟩,
  ⟨4388035,4621657⟩,
  ⟨4387709,4621346⟩,
  ⟨4387383,4621035⟩,
  ⟨4387057,4620725⟩,
  ⟨4386732,4620414⟩,
  ⟨4386407,4620104⟩,
  ⟨4386082,4619794⟩,
  ⟨4385757,4619484⟩,
  ⟨4385433,4619175⟩,
  ⟨4385108,4618865⟩,
  ⟨4384784,4618556⟩
]

theorem screenA165100Block01312_01344 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01312 screenA165100Boundary01344 screenA165100Rows01312_01344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 1312 screenA165100Rows01312_01344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows01344_01376 : List CellEndpoint := [
  ⟨4384460,4618247⟩,
  ⟨4384137,4617938⟩,
  ⟨4383813,4617630⟩,
  ⟨4383490,4617321⟩,
  ⟨4383167,4617013⟩,
  ⟨4382844,4616705⟩,
  ⟨4382522,4616398⟩,
  ⟨4382200,4616090⟩,
  ⟨4381878,4615783⟩,
  ⟨4381556,4615476⟩,
  ⟨4381234,4615169⟩,
  ⟨4380913,4614862⟩,
  ⟨4380591,4614556⟩,
  ⟨4380270,4614250⟩,
  ⟨4379950,4613943⟩,
  ⟨4379629,4613638⟩,
  ⟨4379309,4613332⟩,
  ⟨4378988,4613027⟩,
  ⟨4378668,4612721⟩,
  ⟨4378349,4612416⟩,
  ⟨4378029,4612112⟩,
  ⟨4377710,4611807⟩,
  ⟨4377391,4611503⟩,
  ⟨4377072,4611198⟩,
  ⟨4376753,4610894⟩,
  ⟨4376435,4610591⟩,
  ⟨4376117,4610287⟩,
  ⟨4375799,4609984⟩,
  ⟨4375481,4609681⟩,
  ⟨4375163,4609378⟩,
  ⟨4374846,4609075⟩,
  ⟨4374528,4608772⟩
]

theorem screenA165100Block01344_01376 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01344 screenA165100Boundary01376 screenA165100Rows01344_01376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 1344 screenA165100Rows01344_01376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows01376_01408 : List CellEndpoint := [
  ⟨4374211,4608470⟩,
  ⟨4373895,4608168⟩,
  ⟨4373578,4607866⟩,
  ⟨4373262,4607564⟩,
  ⟨4372946,4607262⟩,
  ⟨4372630,4606961⟩,
  ⟨4372314,4606660⟩,
  ⟨4371998,4606359⟩,
  ⟨4371683,4606058⟩,
  ⟨4371368,4605758⟩,
  ⟨4371053,4605457⟩,
  ⟨4370738,4605157⟩,
  ⟨4370424,4604857⟩,
  ⟨4370110,4604557⟩,
  ⟨4369796,4604258⟩,
  ⟨4369482,4603958⟩,
  ⟨4369168,4603659⟩,
  ⟨4368854,4603360⟩,
  ⟨4368541,4603061⟩,
  ⟨4368228,4602763⟩,
  ⟨4367915,4602464⟩,
  ⟨4367603,4602166⟩,
  ⟨4367290,4601868⟩,
  ⟨4366978,4601570⟩,
  ⟨4366666,4601273⟩,
  ⟨4366354,4600975⟩,
  ⟨4366042,4600678⟩,
  ⟨4365731,4600381⟩,
  ⟨4365420,4600084⟩,
  ⟨4365109,4599788⟩,
  ⟨4364798,4599491⟩,
  ⟨4364487,4599195⟩
]

theorem screenA165100Block01376_01408 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01376 screenA165100Boundary01408 screenA165100Rows01376_01408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 1376 screenA165100Rows01376_01408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows01408_01440 : List CellEndpoint := [
  ⟨4364177,4598899⟩,
  ⟨4363867,4598603⟩,
  ⟨4363557,4598307⟩,
  ⟨4363247,4598012⟩,
  ⟨4362937,4597717⟩,
  ⟨4362628,4597422⟩,
  ⟨4362318,4597127⟩,
  ⟨4362009,4596832⟩,
  ⟨4361700,4596537⟩,
  ⟨4361392,4596243⟩,
  ⟨4361083,4595949⟩,
  ⟨4360775,4595655⟩,
  ⟨4360467,4595361⟩,
  ⟨4360159,4595068⟩,
  ⟨4359852,4594774⟩,
  ⟨4359544,4594481⟩,
  ⟨4359237,4594188⟩,
  ⟨4358930,4593895⟩,
  ⟨4358623,4593603⟩,
  ⟨4358316,4593310⟩,
  ⟨4358010,4593018⟩,
  ⟨4357703,4592726⟩,
  ⟨4357397,4592434⟩,
  ⟨4357091,4592142⟩,
  ⟨4356786,4591851⟩,
  ⟨4356480,4591559⟩,
  ⟨4356175,4591268⟩,
  ⟨4355870,4590977⟩,
  ⟨4355565,4590687⟩,
  ⟨4355260,4590396⟩,
  ⟨4354956,4590106⟩,
  ⟨4354651,4589815⟩
]

theorem screenA165100Block01408_01440 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01408 screenA165100Boundary01440 screenA165100Rows01408_01440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 1408 screenA165100Rows01408_01440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows01440_01472 : List CellEndpoint := [
  ⟨4354347,4589525⟩,
  ⟨4354043,4589236⟩,
  ⟨4353739,4588946⟩,
  ⟨4353436,4588656⟩,
  ⟨4353132,4588367⟩,
  ⟨4352829,4588078⟩,
  ⟨4352526,4587789⟩,
  ⟨4352223,4587500⟩,
  ⟨4351921,4587212⟩,
  ⟨4351618,4586923⟩,
  ⟨4351316,4586635⟩,
  ⟨4351014,4586347⟩,
  ⟨4350712,4586059⟩,
  ⟨4350410,4585772⟩,
  ⟨4350109,4585484⟩,
  ⟨4349807,4585197⟩,
  ⟨4349506,4584910⟩,
  ⟨4349205,4584623⟩,
  ⟨4348904,4584336⟩,
  ⟨4348604,4584050⟩,
  ⟨4348304,4583763⟩,
  ⟨4348003,4583477⟩,
  ⟨4347703,4583191⟩,
  ⟨4347404,4582905⟩,
  ⟨4347104,4582620⟩,
  ⟨4346804,4582334⟩,
  ⟨4346505,4582049⟩,
  ⟨4346206,4581764⟩,
  ⟨4345907,4581479⟩,
  ⟨4345608,4581194⟩,
  ⟨4345310,4580909⟩,
  ⟨4345012,4580625⟩
]

theorem screenA165100Block01440_01472 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01440 screenA165100Boundary01472 screenA165100Rows01440_01472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 1440 screenA165100Rows01440_01472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows01472_01504 : List CellEndpoint := [
  ⟨4344713,4580341⟩,
  ⟨4344415,4580057⟩,
  ⟨4344118,4579773⟩,
  ⟨4343820,4579489⟩,
  ⟨4343523,4579206⟩,
  ⟨4343225,4578922⟩,
  ⟨4342928,4578639⟩,
  ⟨4342631,4578356⟩,
  ⟨4342335,4578073⟩,
  ⟨4342038,4577790⟩,
  ⟨4341742,4577508⟩,
  ⟨4341446,4577226⟩,
  ⟨4341150,4576944⟩,
  ⟨4340854,4576662⟩,
  ⟨4340558,4576380⟩,
  ⟨4340263,4576098⟩,
  ⟨4339968,4575817⟩,
  ⟨4339673,4575535⟩,
  ⟨4339378,4575254⟩,
  ⟨4339083,4574973⟩,
  ⟨4338788,4574693⟩,
  ⟨4338494,4574412⟩,
  ⟨4338200,4574132⟩,
  ⟨4337906,4573852⟩,
  ⟨4337612,4573571⟩,
  ⟨4337318,4573292⟩,
  ⟨4337025,4573012⟩,
  ⟨4336732,4572732⟩,
  ⟨4336439,4572453⟩,
  ⟨4336146,4572174⟩,
  ⟨4335853,4571895⟩,
  ⟨4335560,4571616⟩
]

theorem screenA165100Block01472_01504 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01472 screenA165100Boundary01504 screenA165100Rows01472_01504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 1472 screenA165100Rows01472_01504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows01504_01536 : List CellEndpoint := [
  ⟨4335268,4571337⟩,
  ⟨4334976,4571059⟩,
  ⟨4334684,4570780⟩,
  ⟨4334392,4570502⟩,
  ⟨4334100,4570224⟩,
  ⟨4333809,4569946⟩,
  ⟨4333517,4569668⟩,
  ⟨4333226,4569391⟩,
  ⟨4332935,4569114⟩,
  ⟨4332644,4568836⟩,
  ⟨4332354,4568559⟩,
  ⟨4332063,4568283⟩,
  ⟨4331773,4568006⟩,
  ⟨4331483,4567729⟩,
  ⟨4331193,4567453⟩,
  ⟨4330903,4567177⟩,
  ⟨4330613,4566901⟩,
  ⟨4330324,4566625⟩,
  ⟨4330035,4566349⟩,
  ⟨4329746,4566074⟩,
  ⟨4329457,4565799⟩,
  ⟨4329168,4565523⟩,
  ⟨4328879,4565248⟩,
  ⟨4328591,4564973⟩,
  ⟨4328303,4564699⟩,
  ⟨4328015,4564424⟩,
  ⟨4327727,4564150⟩,
  ⟨4327439,4563876⟩,
  ⟨4327151,4563602⟩,
  ⟨4326864,4563328⟩,
  ⟨4326577,4563054⟩,
  ⟨4326290,4562781⟩
]

theorem screenA165100Block01504_01536 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01504 screenA165100Boundary01536 screenA165100Rows01504_01536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 1504 screenA165100Rows01504_01536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows01024_01088 : List CellEndpoint := screenA165100Rows01024_01056++screenA165100Rows01056_01088
theorem screenA165100Block01024_01088 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01024 screenA165100Boundary01088 screenA165100Rows01024_01088 :=
  screenA165100Block01024_01056.append screenA165100Block01056_01088

def screenA165100Rows01088_01152 : List CellEndpoint := screenA165100Rows01088_01120++screenA165100Rows01120_01152
theorem screenA165100Block01088_01152 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01088 screenA165100Boundary01152 screenA165100Rows01088_01152 :=
  screenA165100Block01088_01120.append screenA165100Block01120_01152

def screenA165100Rows01024_01152 : List CellEndpoint := screenA165100Rows01024_01088++screenA165100Rows01088_01152
theorem screenA165100Block01024_01152 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01024 screenA165100Boundary01152 screenA165100Rows01024_01152 :=
  screenA165100Block01024_01088.append screenA165100Block01088_01152

def screenA165100Rows01152_01216 : List CellEndpoint := screenA165100Rows01152_01184++screenA165100Rows01184_01216
theorem screenA165100Block01152_01216 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01152 screenA165100Boundary01216 screenA165100Rows01152_01216 :=
  screenA165100Block01152_01184.append screenA165100Block01184_01216

def screenA165100Rows01216_01280 : List CellEndpoint := screenA165100Rows01216_01248++screenA165100Rows01248_01280
theorem screenA165100Block01216_01280 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01216 screenA165100Boundary01280 screenA165100Rows01216_01280 :=
  screenA165100Block01216_01248.append screenA165100Block01248_01280

def screenA165100Rows01152_01280 : List CellEndpoint := screenA165100Rows01152_01216++screenA165100Rows01216_01280
theorem screenA165100Block01152_01280 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01152 screenA165100Boundary01280 screenA165100Rows01152_01280 :=
  screenA165100Block01152_01216.append screenA165100Block01216_01280

def screenA165100Rows01024_01280 : List CellEndpoint := screenA165100Rows01024_01152++screenA165100Rows01152_01280
theorem screenA165100Block01024_01280 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01024 screenA165100Boundary01280 screenA165100Rows01024_01280 :=
  screenA165100Block01024_01152.append screenA165100Block01152_01280

def screenA165100Rows01280_01344 : List CellEndpoint := screenA165100Rows01280_01312++screenA165100Rows01312_01344
theorem screenA165100Block01280_01344 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01280 screenA165100Boundary01344 screenA165100Rows01280_01344 :=
  screenA165100Block01280_01312.append screenA165100Block01312_01344

def screenA165100Rows01344_01408 : List CellEndpoint := screenA165100Rows01344_01376++screenA165100Rows01376_01408
theorem screenA165100Block01344_01408 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01344 screenA165100Boundary01408 screenA165100Rows01344_01408 :=
  screenA165100Block01344_01376.append screenA165100Block01376_01408

def screenA165100Rows01280_01408 : List CellEndpoint := screenA165100Rows01280_01344++screenA165100Rows01344_01408
theorem screenA165100Block01280_01408 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01280 screenA165100Boundary01408 screenA165100Rows01280_01408 :=
  screenA165100Block01280_01344.append screenA165100Block01344_01408

def screenA165100Rows01408_01472 : List CellEndpoint := screenA165100Rows01408_01440++screenA165100Rows01440_01472
theorem screenA165100Block01408_01472 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01408 screenA165100Boundary01472 screenA165100Rows01408_01472 :=
  screenA165100Block01408_01440.append screenA165100Block01440_01472

def screenA165100Rows01472_01536 : List CellEndpoint := screenA165100Rows01472_01504++screenA165100Rows01504_01536
theorem screenA165100Block01472_01536 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01472 screenA165100Boundary01536 screenA165100Rows01472_01536 :=
  screenA165100Block01472_01504.append screenA165100Block01504_01536

def screenA165100Rows01408_01536 : List CellEndpoint := screenA165100Rows01408_01472++screenA165100Rows01472_01536
theorem screenA165100Block01408_01536 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01408 screenA165100Boundary01536 screenA165100Rows01408_01536 :=
  screenA165100Block01408_01472.append screenA165100Block01472_01536

def screenA165100Rows01280_01536 : List CellEndpoint := screenA165100Rows01280_01408++screenA165100Rows01408_01536
theorem screenA165100Block01280_01536 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01280 screenA165100Boundary01536 screenA165100Rows01280_01536 :=
  screenA165100Block01280_01408.append screenA165100Block01408_01536

def screenA165100Rows01024_01536 : List CellEndpoint := screenA165100Rows01024_01280++screenA165100Rows01280_01536
theorem screenA165100Block01024_01536 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01024 screenA165100Boundary01536 screenA165100Rows01024_01536 :=
  screenA165100Block01024_01280.append screenA165100Block01280_01536

end V8.RealModel.ScreenGrid
