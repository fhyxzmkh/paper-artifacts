import V8Math.ScreenA537900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA537900Rows02048_02080 : List CellEndpoint := [
  ⟨4472598,4702237⟩,
  ⟨4472389,4702037⟩,
  ⟨4472181,4701838⟩,
  ⟨4471973,4701639⟩,
  ⟨4471764,4701440⟩,
  ⟨4471556,4701241⟩,
  ⟨4471348,4701042⟩,
  ⟨4471140,4700844⟩,
  ⟨4470932,4700645⟩,
  ⟨4470724,4700446⟩,
  ⟨4470516,4700248⟩,
  ⟨4470309,4700049⟩,
  ⟨4470101,4699851⟩,
  ⟨4469893,4699653⟩,
  ⟨4469686,4699455⟩,
  ⟨4469479,4699257⟩,
  ⟨4469271,4699059⟩,
  ⟨4469064,4698861⟩,
  ⟨4468857,4698663⟩,
  ⟨4468650,4698465⟩,
  ⟨4468443,4698268⟩,
  ⟨4468237,4698070⟩,
  ⟨4468030,4697873⟩,
  ⟨4467823,4697675⟩,
  ⟨4467617,4697478⟩,
  ⟨4467411,4697281⟩,
  ⟨4467204,4697084⟩,
  ⟨4466998,4696887⟩,
  ⟨4466792,4696690⟩,
  ⟨4466586,4696493⟩,
  ⟨4466380,4696296⟩,
  ⟨4466174,4696100⟩
]

theorem screenA537900Block02048_02080 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02048 screenA537900Boundary02080 screenA537900Rows02048_02080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 2048 screenA537900Rows02048_02080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows02080_02112 : List CellEndpoint := [
  ⟨4465968,4695903⟩,
  ⟨4465763,4695707⟩,
  ⟨4465557,4695510⟩,
  ⟨4465351,4695314⟩,
  ⟨4465146,4695118⟩,
  ⟨4464941,4694922⟩,
  ⟨4464735,4694726⟩,
  ⟨4464530,4694530⟩,
  ⟨4464325,4694334⟩,
  ⟨4464120,4694138⟩,
  ⟨4463915,4693942⟩,
  ⟨4463711,4693747⟩,
  ⟨4463506,4693551⟩,
  ⟨4463301,4693356⟩,
  ⟨4463097,4693161⟩,
  ⟨4462892,4692965⟩,
  ⟨4462688,4692770⟩,
  ⟨4462484,4692575⟩,
  ⟨4462280,4692380⟩,
  ⟨4462076,4692185⟩,
  ⟨4461872,4691990⟩,
  ⟨4461668,4691795⟩,
  ⟨4461464,4691601⟩,
  ⟨4461260,4691406⟩,
  ⟨4461057,4691212⟩,
  ⟨4460853,4691017⟩,
  ⟨4460650,4690823⟩,
  ⟨4460446,4690629⟩,
  ⟨4460243,4690435⟩,
  ⟨4460040,4690240⟩,
  ⟨4459837,4690046⟩,
  ⟨4459634,4689853⟩
]

theorem screenA537900Block02080_02112 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02080 screenA537900Boundary02112 screenA537900Rows02080_02112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 2080 screenA537900Rows02080_02112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows02112_02144 : List CellEndpoint := [
  ⟨4459431,4689659⟩,
  ⟨4459228,4689465⟩,
  ⟨4459025,4689271⟩,
  ⟨4458822,4689078⟩,
  ⟨4458620,4688884⟩,
  ⟨4458417,4688691⟩,
  ⟨4458215,4688498⟩,
  ⟨4458013,4688304⟩,
  ⟨4457810,4688111⟩,
  ⟨4457608,4687918⟩,
  ⟨4457406,4687725⟩,
  ⟨4457204,4687532⟩,
  ⟨4457002,4687339⟩,
  ⟨4456801,4687147⟩,
  ⟨4456599,4686954⟩,
  ⟨4456397,4686762⟩,
  ⟨4456196,4686569⟩,
  ⟨4455994,4686377⟩,
  ⟨4455793,4686184⟩,
  ⟨4455592,4685992⟩,
  ⟨4455390,4685800⟩,
  ⟨4455189,4685608⟩,
  ⟨4454988,4685416⟩,
  ⟨4454787,4685224⟩,
  ⟨4454587,4685032⟩,
  ⟨4454386,4684840⟩,
  ⟨4454185,4684649⟩,
  ⟨4453984,4684457⟩,
  ⟨4453784,4684266⟩,
  ⟨4453584,4684074⟩,
  ⟨4453383,4683883⟩,
  ⟨4453183,4683692⟩
]

theorem screenA537900Block02112_02144 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02112 screenA537900Boundary02144 screenA537900Rows02112_02144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 2112 screenA537900Rows02112_02144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows02144_02176 : List CellEndpoint := [
  ⟨4452983,4683501⟩,
  ⟨4452783,4683310⟩,
  ⟨4452583,4683119⟩,
  ⟨4452383,4682928⟩,
  ⟨4452183,4682737⟩,
  ⟨4451983,4682546⟩,
  ⟨4451784,4682355⟩,
  ⟨4451584,4682165⟩,
  ⟨4451385,4681974⟩,
  ⟨4451185,4681784⟩,
  ⟨4450986,4681593⟩,
  ⟨4450787,4681403⟩,
  ⟨4450587,4681213⟩,
  ⟨4450388,4681023⟩,
  ⟨4450189,4680833⟩,
  ⟨4449990,4680643⟩,
  ⟨4449792,4680453⟩,
  ⟨4449593,4680263⟩,
  ⟨4449394,4680074⟩,
  ⟨4449196,4679884⟩,
  ⟨4448997,4679695⟩,
  ⟨4448799,4679505⟩,
  ⟨4448601,4679316⟩,
  ⟨4448402,4679126⟩,
  ⟨4448204,4678937⟩,
  ⟨4448006,4678748⟩,
  ⟨4447808,4678559⟩,
  ⟨4447610,4678370⟩,
  ⟨4447412,4678181⟩,
  ⟨4447215,4677992⟩,
  ⟨4447017,4677804⟩,
  ⟨4446819,4677615⟩
]

theorem screenA537900Block02144_02176 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02144 screenA537900Boundary02176 screenA537900Rows02144_02176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 2144 screenA537900Rows02144_02176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows02176_02208 : List CellEndpoint := [
  ⟨4446622,4677426⟩,
  ⟨4446425,4677238⟩,
  ⟨4446227,4677049⟩,
  ⟨4446030,4676861⟩,
  ⟨4445833,4676673⟩,
  ⟨4445636,4676485⟩,
  ⟨4445439,4676297⟩,
  ⟨4445242,4676109⟩,
  ⟨4445045,4675921⟩,
  ⟨4444848,4675733⟩,
  ⟨4444652,4675545⟩,
  ⟨4444455,4675357⟩,
  ⟨4444259,4675170⟩,
  ⟨4444062,4674982⟩,
  ⟨4443866,4674795⟩,
  ⟨4443670,4674607⟩,
  ⟨4443473,4674420⟩,
  ⟨4443277,4674233⟩,
  ⟨4443081,4674046⟩,
  ⟨4442885,4673858⟩,
  ⟨4442690,4673671⟩,
  ⟨4442494,4673485⟩,
  ⟨4442298,4673298⟩,
  ⟨4442103,4673111⟩,
  ⟨4441907,4672924⟩,
  ⟨4441712,4672738⟩,
  ⟨4441516,4672551⟩,
  ⟨4441321,4672365⟩,
  ⟨4441126,4672178⟩,
  ⟨4440931,4671992⟩,
  ⟨4440736,4671806⟩,
  ⟨4440541,4671620⟩
]

theorem screenA537900Block02176_02208 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02176 screenA537900Boundary02208 screenA537900Rows02176_02208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 2176 screenA537900Rows02176_02208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows02208_02240 : List CellEndpoint := [
  ⟨4440346,4671434⟩,
  ⟨4440151,4671248⟩,
  ⟨4439956,4671062⟩,
  ⟨4439762,4670876⟩,
  ⟨4439567,4670690⟩,
  ⟨4439373,4670504⟩,
  ⟨4439178,4670319⟩,
  ⟨4438984,4670133⟩,
  ⟨4438790,4669948⟩,
  ⟨4438596,4669763⟩,
  ⟨4438402,4669577⟩,
  ⟨4438208,4669392⟩,
  ⟨4438014,4669207⟩,
  ⟨4437820,4669022⟩,
  ⟨4437626,4668837⟩,
  ⟨4437432,4668652⟩,
  ⟨4437239,4668467⟩,
  ⟨4437045,4668282⟩,
  ⟨4436852,4668098⟩,
  ⟨4436658,4667913⟩,
  ⟨4436465,4667729⟩,
  ⟨4436272,4667544⟩,
  ⟨4436079,4667360⟩,
  ⟨4435886,4667175⟩,
  ⟨4435693,4666991⟩,
  ⟨4435500,4666807⟩,
  ⟨4435307,4666623⟩,
  ⟨4435114,4666439⟩,
  ⟨4434922,4666255⟩,
  ⟨4434729,4666071⟩,
  ⟨4434537,4665887⟩,
  ⟨4434344,4665704⟩
]

theorem screenA537900Block02208_02240 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02208 screenA537900Boundary02240 screenA537900Rows02208_02240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 2208 screenA537900Rows02208_02240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows02240_02272 : List CellEndpoint := [
  ⟨4434152,4665520⟩,
  ⟨4433960,4665337⟩,
  ⟨4433768,4665153⟩,
  ⟨4433575,4664970⟩,
  ⟨4433383,4664786⟩,
  ⟨4433191,4664603⟩,
  ⟨4433000,4664420⟩,
  ⟨4432808,4664237⟩,
  ⟨4432616,4664054⟩,
  ⟨4432424,4663871⟩,
  ⟨4432233,4663688⟩,
  ⟨4432041,4663505⟩,
  ⟨4431850,4663323⟩,
  ⟨4431659,4663140⟩,
  ⟨4431467,4662957⟩,
  ⟨4431276,4662775⟩,
  ⟨4431085,4662592⟩,
  ⟨4430894,4662410⟩,
  ⟨4430703,4662228⟩,
  ⟨4430512,4662046⟩,
  ⟨4430322,4661864⟩,
  ⟨4430131,4661682⟩,
  ⟨4429940,4661500⟩,
  ⟨4429750,4661318⟩,
  ⟨4429559,4661136⟩,
  ⟨4429369,4660954⟩,
  ⟨4429178,4660772⟩,
  ⟨4428988,4660591⟩,
  ⟨4428798,4660409⟩,
  ⟨4428608,4660228⟩,
  ⟨4428418,4660046⟩,
  ⟨4428228,4659865⟩
]

theorem screenA537900Block02240_02272 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02240 screenA537900Boundary02272 screenA537900Rows02240_02272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 2240 screenA537900Rows02240_02272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows02272_02304 : List CellEndpoint := [
  ⟨4428038,4659684⟩,
  ⟨4427848,4659503⟩,
  ⟨4427659,4659322⟩,
  ⟨4427469,4659141⟩,
  ⟨4427279,4658960⟩,
  ⟨4427090,4658779⟩,
  ⟨4426901,4658598⟩,
  ⟨4426711,4658417⟩,
  ⟨4426522,4658237⟩,
  ⟨4426333,4658056⟩,
  ⟨4426144,4657875⟩,
  ⟨4425955,4657695⟩,
  ⟨4425766,4657515⟩,
  ⟨4425577,4657334⟩,
  ⟨4425388,4657154⟩,
  ⟨4425199,4656974⟩,
  ⟨4425011,4656794⟩,
  ⟨4424822,4656614⟩,
  ⟨4424633,4656434⟩,
  ⟨4424445,4656254⟩,
  ⟨4424257,4656074⟩,
  ⟨4424068,4655895⟩,
  ⟨4423880,4655715⟩,
  ⟨4423692,4655535⟩,
  ⟨4423504,4655356⟩,
  ⟨4423316,4655176⟩,
  ⟨4423128,4654997⟩,
  ⟨4422940,4654818⟩,
  ⟨4422753,4654639⟩,
  ⟨4422565,4654459⟩,
  ⟨4422377,4654280⟩,
  ⟨4422190,4654101⟩
]

theorem screenA537900Block02272_02304 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02272 screenA537900Boundary02304 screenA537900Rows02272_02304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 2272 screenA537900Rows02272_02304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows02304_02336 : List CellEndpoint := [
  ⟨4422002,4653922⟩,
  ⟨4421815,4653744⟩,
  ⟨4421627,4653565⟩,
  ⟨4421440,4653386⟩,
  ⟨4421253,4653207⟩,
  ⟨4421066,4653029⟩,
  ⟨4420879,4652850⟩,
  ⟨4420692,4652672⟩,
  ⟨4420505,4652494⟩,
  ⟨4420318,4652315⟩,
  ⟨4420132,4652137⟩,
  ⟨4419945,4651959⟩,
  ⟨4419758,4651781⟩,
  ⟨4419572,4651603⟩,
  ⟨4419385,4651425⟩,
  ⟨4419199,4651247⟩,
  ⟨4419013,4651069⟩,
  ⟨4418827,4650892⟩,
  ⟨4418640,4650714⟩,
  ⟨4418454,4650536⟩,
  ⟨4418268,4650359⟩,
  ⟨4418082,4650181⟩,
  ⟨4417897,4650004⟩,
  ⟨4417711,4649827⟩,
  ⟨4417525,4649649⟩,
  ⟨4417339,4649472⟩,
  ⟨4417154,4649295⟩,
  ⟨4416968,4649118⟩,
  ⟨4416783,4648941⟩,
  ⟨4416598,4648764⟩,
  ⟨4416412,4648588⟩,
  ⟨4416227,4648411⟩
]

theorem screenA537900Block02304_02336 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02304 screenA537900Boundary02336 screenA537900Rows02304_02336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 2304 screenA537900Rows02304_02336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows02336_02368 : List CellEndpoint := [
  ⟨4416042,4648234⟩,
  ⟨4415857,4648058⟩,
  ⟨4415672,4647881⟩,
  ⟨4415487,4647705⟩,
  ⟨4415302,4647528⟩,
  ⟨4415118,4647352⟩,
  ⟨4414933,4647176⟩,
  ⟨4414748,4646999⟩,
  ⟨4414564,4646823⟩,
  ⟨4414379,4646647⟩,
  ⟨4414195,4646471⟩,
  ⟨4414010,4646295⟩,
  ⟨4413826,4646119⟩,
  ⟨4413642,4645944⟩,
  ⟨4413458,4645768⟩,
  ⟨4413274,4645592⟩,
  ⟨4413090,4645417⟩,
  ⟨4412906,4645241⟩,
  ⟨4412722,4645066⟩,
  ⟨4412538,4644890⟩,
  ⟨4412355,4644715⟩,
  ⟨4412171,4644540⟩,
  ⟨4411987,4644365⟩,
  ⟨4411804,4644190⟩,
  ⟨4411621,4644015⟩,
  ⟨4411437,4643840⟩,
  ⟨4411254,4643665⟩,
  ⟨4411071,4643490⟩,
  ⟨4410888,4643315⟩,
  ⟨4410705,4643141⟩,
  ⟨4410522,4642966⟩,
  ⟨4410339,4642791⟩
]

theorem screenA537900Block02336_02368 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02336 screenA537900Boundary02368 screenA537900Rows02336_02368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 2336 screenA537900Rows02336_02368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows02368_02400 : List CellEndpoint := [
  ⟨4410156,4642617⟩,
  ⟨4409973,4642442⟩,
  ⟨4409790,4642268⟩,
  ⟨4409608,4642094⟩,
  ⟨4409425,4641920⟩,
  ⟨4409243,4641745⟩,
  ⟨4409060,4641571⟩,
  ⟨4408878,4641397⟩,
  ⟨4408695,4641223⟩,
  ⟨4408513,4641050⟩,
  ⟨4408331,4640876⟩,
  ⟨4408149,4640702⟩,
  ⟨4407967,4640528⟩,
  ⟨4407785,4640355⟩,
  ⟨4407603,4640181⟩,
  ⟨4407421,4640008⟩,
  ⟨4407240,4639834⟩,
  ⟨4407058,4639661⟩,
  ⟨4406876,4639488⟩,
  ⟨4406695,4639315⟩,
  ⟨4406513,4639141⟩,
  ⟨4406332,4638968⟩,
  ⟨4406151,4638795⟩,
  ⟨4405969,4638622⟩,
  ⟨4405788,4638449⟩,
  ⟨4405607,4638277⟩,
  ⟨4405426,4638104⟩,
  ⟨4405245,4637931⟩,
  ⟨4405064,4637759⟩,
  ⟨4404883,4637586⟩,
  ⟨4404703,4637414⟩,
  ⟨4404522,4637241⟩
]

theorem screenA537900Block02368_02400 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02368 screenA537900Boundary02400 screenA537900Rows02368_02400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 2368 screenA537900Rows02368_02400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows02400_02432 : List CellEndpoint := [
  ⟨4404341,4637069⟩,
  ⟨4404161,4636897⟩,
  ⟨4403980,4636724⟩,
  ⟨4403800,4636552⟩,
  ⟨4403620,4636380⟩,
  ⟨4403439,4636208⟩,
  ⟨4403259,4636036⟩,
  ⟨4403079,4635864⟩,
  ⟨4402899,4635692⟩,
  ⟨4402719,4635521⟩,
  ⟨4402539,4635349⟩,
  ⟨4402359,4635177⟩,
  ⟨4402179,4635006⟩,
  ⟨4401999,4634834⟩,
  ⟨4401820,4634663⟩,
  ⟨4401640,4634492⟩,
  ⟨4401461,4634320⟩,
  ⟨4401281,4634149⟩,
  ⟨4401102,4633978⟩,
  ⟨4400922,4633807⟩,
  ⟨4400743,4633636⟩,
  ⟨4400564,4633465⟩,
  ⟨4400385,4633294⟩,
  ⟨4400206,4633123⟩,
  ⟨4400027,4632952⟩,
  ⟨4399848,4632782⟩,
  ⟨4399669,4632611⟩,
  ⟨4399490,4632440⟩,
  ⟨4399311,4632270⟩,
  ⟨4399133,4632099⟩,
  ⟨4398954,4631929⟩,
  ⟨4398776,4631759⟩
]

theorem screenA537900Block02400_02432 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02400 screenA537900Boundary02432 screenA537900Rows02400_02432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 2400 screenA537900Rows02400_02432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows02432_02464 : List CellEndpoint := [
  ⟨4398597,4631588⟩,
  ⟨4398419,4631418⟩,
  ⟨4398240,4631248⟩,
  ⟨4398062,4631078⟩,
  ⟨4397884,4630908⟩,
  ⟨4397706,4630738⟩,
  ⟨4397528,4630568⟩,
  ⟨4397350,4630398⟩,
  ⟨4397172,4630229⟩,
  ⟨4396994,4630059⟩,
  ⟨4396816,4629889⟩,
  ⟨4396638,4629720⟩,
  ⟨4396461,4629550⟩,
  ⟨4396283,4629381⟩,
  ⟨4396105,4629211⟩,
  ⟨4395928,4629042⟩,
  ⟨4395751,4628873⟩,
  ⟨4395573,4628704⟩,
  ⟨4395396,4628535⟩,
  ⟨4395219,4628366⟩,
  ⟨4395042,4628197⟩,
  ⟨4394865,4628028⟩,
  ⟨4394688,4627859⟩,
  ⟨4394511,4627690⟩,
  ⟨4394334,4627521⟩,
  ⟨4394157,4627353⟩,
  ⟨4393980,4627184⟩,
  ⟨4393803,4627015⟩,
  ⟨4393627,4626847⟩,
  ⟨4393450,4626678⟩,
  ⟨4393274,4626510⟩,
  ⟨4393097,4626342⟩
]

theorem screenA537900Block02432_02464 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02432 screenA537900Boundary02464 screenA537900Rows02432_02464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 2432 screenA537900Rows02432_02464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows02464_02496 : List CellEndpoint := [
  ⟨4392921,4626174⟩,
  ⟨4392745,4626005⟩,
  ⟨4392569,4625837⟩,
  ⟨4392392,4625669⟩,
  ⟨4392216,4625501⟩,
  ⟨4392040,4625333⟩,
  ⟨4391864,4625166⟩,
  ⟨4391688,4624998⟩,
  ⟨4391513,4624830⟩,
  ⟨4391337,4624662⟩,
  ⟨4391161,4624495⟩,
  ⟨4390985,4624327⟩,
  ⟨4390810,4624160⟩,
  ⟨4390634,4623992⟩,
  ⟨4390459,4623825⟩,
  ⟨4390283,4623658⟩,
  ⟨4390108,4623490⟩,
  ⟨4389933,4623323⟩,
  ⟨4389758,4623156⟩,
  ⟨4389583,4622989⟩,
  ⟨4389407,4622822⟩,
  ⟨4389232,4622655⟩,
  ⟨4389058,4622488⟩,
  ⟨4388883,4622321⟩,
  ⟨4388708,4622155⟩,
  ⟨4388533,4621988⟩,
  ⟨4388358,4621821⟩,
  ⟨4388184,4621655⟩,
  ⟨4388009,4621488⟩,
  ⟨4387835,4621322⟩,
  ⟨4387660,4621156⟩,
  ⟨4387486,4620989⟩
]

theorem screenA537900Block02464_02496 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02464 screenA537900Boundary02496 screenA537900Rows02464_02496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 2464 screenA537900Rows02464_02496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows02496_02528 : List CellEndpoint := [
  ⟨4387312,4620823⟩,
  ⟨4387137,4620657⟩,
  ⟨4386963,4620491⟩,
  ⟨4386789,4620325⟩,
  ⟨4386615,4620159⟩,
  ⟨4386441,4619993⟩,
  ⟨4386267,4619827⟩,
  ⟨4386093,4619661⟩,
  ⟨4385920,4619495⟩,
  ⟨4385746,4619329⟩,
  ⟨4385572,4619164⟩,
  ⟨4385398,4618998⟩,
  ⟨4385225,4618833⟩,
  ⟨4385051,4618667⟩,
  ⟨4384878,4618502⟩,
  ⟨4384705,4618336⟩,
  ⟨4384531,4618171⟩,
  ⟨4384358,4618006⟩,
  ⟨4384185,4617841⟩,
  ⟨4384012,4617676⟩,
  ⟨4383839,4617511⟩,
  ⟨4383666,4617346⟩,
  ⟨4383493,4617181⟩,
  ⟨4383320,4617016⟩,
  ⟨4383147,4616851⟩,
  ⟨4382975,4616686⟩,
  ⟨4382802,4616522⟩,
  ⟨4382629,4616357⟩,
  ⟨4382457,4616193⟩,
  ⟨4382284,4616028⟩,
  ⟨4382112,4615864⟩,
  ⟨4381940,4615699⟩
]

theorem screenA537900Block02496_02528 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02496 screenA537900Boundary02528 screenA537900Rows02496_02528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 2496 screenA537900Rows02496_02528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows02528_02560 : List CellEndpoint := [
  ⟨4381767,4615535⟩,
  ⟨4381595,4615371⟩,
  ⟨4381423,4615206⟩,
  ⟨4381251,4615042⟩,
  ⟨4381079,4614878⟩,
  ⟨4380907,4614714⟩,
  ⟨4380735,4614550⟩,
  ⟨4380563,4614386⟩,
  ⟨4380391,4614222⟩,
  ⟨4380219,4614059⟩,
  ⟨4380048,4613895⟩,
  ⟨4379876,4613731⟩,
  ⟨4379704,4613568⟩,
  ⟨4379533,4613404⟩,
  ⟨4379362,4613241⟩,
  ⟨4379190,4613077⟩,
  ⟨4379019,4612914⟩,
  ⟨4378848,4612750⟩,
  ⟨4378676,4612587⟩,
  ⟨4378505,4612424⟩,
  ⟨4378334,4612261⟩,
  ⟨4378163,4612098⟩,
  ⟨4377992,4611935⟩,
  ⟨4377821,4611772⟩,
  ⟨4377651,4611609⟩,
  ⟨4377480,4611446⟩,
  ⟨4377309,4611283⟩,
  ⟨4377139,4611121⟩,
  ⟨4376968,4610958⟩,
  ⟨4376797,4610795⟩,
  ⟨4376627,4610633⟩,
  ⟨4376457,4610470⟩
]

theorem screenA537900Block02528_02560 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02528 screenA537900Boundary02560 screenA537900Rows02528_02560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 2528 screenA537900Rows02528_02560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows02048_02112 : List CellEndpoint := screenA537900Rows02048_02080++screenA537900Rows02080_02112
theorem screenA537900Block02048_02112 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02048 screenA537900Boundary02112 screenA537900Rows02048_02112 :=
  screenA537900Block02048_02080.append screenA537900Block02080_02112

def screenA537900Rows02112_02176 : List CellEndpoint := screenA537900Rows02112_02144++screenA537900Rows02144_02176
theorem screenA537900Block02112_02176 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02112 screenA537900Boundary02176 screenA537900Rows02112_02176 :=
  screenA537900Block02112_02144.append screenA537900Block02144_02176

def screenA537900Rows02048_02176 : List CellEndpoint := screenA537900Rows02048_02112++screenA537900Rows02112_02176
theorem screenA537900Block02048_02176 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02048 screenA537900Boundary02176 screenA537900Rows02048_02176 :=
  screenA537900Block02048_02112.append screenA537900Block02112_02176

def screenA537900Rows02176_02240 : List CellEndpoint := screenA537900Rows02176_02208++screenA537900Rows02208_02240
theorem screenA537900Block02176_02240 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02176 screenA537900Boundary02240 screenA537900Rows02176_02240 :=
  screenA537900Block02176_02208.append screenA537900Block02208_02240

def screenA537900Rows02240_02304 : List CellEndpoint := screenA537900Rows02240_02272++screenA537900Rows02272_02304
theorem screenA537900Block02240_02304 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02240 screenA537900Boundary02304 screenA537900Rows02240_02304 :=
  screenA537900Block02240_02272.append screenA537900Block02272_02304

def screenA537900Rows02176_02304 : List CellEndpoint := screenA537900Rows02176_02240++screenA537900Rows02240_02304
theorem screenA537900Block02176_02304 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02176 screenA537900Boundary02304 screenA537900Rows02176_02304 :=
  screenA537900Block02176_02240.append screenA537900Block02240_02304

def screenA537900Rows02048_02304 : List CellEndpoint := screenA537900Rows02048_02176++screenA537900Rows02176_02304
theorem screenA537900Block02048_02304 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02048 screenA537900Boundary02304 screenA537900Rows02048_02304 :=
  screenA537900Block02048_02176.append screenA537900Block02176_02304

def screenA537900Rows02304_02368 : List CellEndpoint := screenA537900Rows02304_02336++screenA537900Rows02336_02368
theorem screenA537900Block02304_02368 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02304 screenA537900Boundary02368 screenA537900Rows02304_02368 :=
  screenA537900Block02304_02336.append screenA537900Block02336_02368

def screenA537900Rows02368_02432 : List CellEndpoint := screenA537900Rows02368_02400++screenA537900Rows02400_02432
theorem screenA537900Block02368_02432 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02368 screenA537900Boundary02432 screenA537900Rows02368_02432 :=
  screenA537900Block02368_02400.append screenA537900Block02400_02432

def screenA537900Rows02304_02432 : List CellEndpoint := screenA537900Rows02304_02368++screenA537900Rows02368_02432
theorem screenA537900Block02304_02432 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02304 screenA537900Boundary02432 screenA537900Rows02304_02432 :=
  screenA537900Block02304_02368.append screenA537900Block02368_02432

def screenA537900Rows02432_02496 : List CellEndpoint := screenA537900Rows02432_02464++screenA537900Rows02464_02496
theorem screenA537900Block02432_02496 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02432 screenA537900Boundary02496 screenA537900Rows02432_02496 :=
  screenA537900Block02432_02464.append screenA537900Block02464_02496

def screenA537900Rows02496_02560 : List CellEndpoint := screenA537900Rows02496_02528++screenA537900Rows02528_02560
theorem screenA537900Block02496_02560 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02496 screenA537900Boundary02560 screenA537900Rows02496_02560 :=
  screenA537900Block02496_02528.append screenA537900Block02528_02560

def screenA537900Rows02432_02560 : List CellEndpoint := screenA537900Rows02432_02496++screenA537900Rows02496_02560
theorem screenA537900Block02432_02560 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02432 screenA537900Boundary02560 screenA537900Rows02432_02560 :=
  screenA537900Block02432_02496.append screenA537900Block02496_02560

def screenA537900Rows02304_02560 : List CellEndpoint := screenA537900Rows02304_02432++screenA537900Rows02432_02560
theorem screenA537900Block02304_02560 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02304 screenA537900Boundary02560 screenA537900Rows02304_02560 :=
  screenA537900Block02304_02432.append screenA537900Block02432_02560

def screenA537900Rows02048_02560 : List CellEndpoint := screenA537900Rows02048_02304++screenA537900Rows02304_02560
theorem screenA537900Block02048_02560 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02048 screenA537900Boundary02560 screenA537900Rows02048_02560 :=
  screenA537900Block02048_02304.append screenA537900Block02304_02560

end V8.RealModel.ScreenGrid
