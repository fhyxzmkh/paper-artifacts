import V8Math.ScreenB546400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB546400Rows02048_02080 : List CellEndpoint := [
  ⟨4475971,4705458⟩,
  ⟨4475763,4705258⟩,
  ⟨4475554,4705059⟩,
  ⟨4475346,4704860⟩,
  ⟨4475138,4704661⟩,
  ⟨4474930,4704463⟩,
  ⟨4474722,4704264⟩,
  ⟨4474514,4704065⟩,
  ⟨4474306,4703867⟩,
  ⟨4474098,4703668⟩,
  ⟨4473891,4703470⟩,
  ⟨4473683,4703272⟩,
  ⟨4473476,4703073⟩,
  ⟨4473268,4702875⟩,
  ⟨4473061,4702677⟩,
  ⟨4472854,4702479⟩,
  ⟨4472647,4702282⟩,
  ⟨4472440,4702084⟩,
  ⟨4472233,4701886⟩,
  ⟨4472026,4701689⟩,
  ⟨4471819,4701491⟩,
  ⟨4471613,4701294⟩,
  ⟨4471406,4701096⟩,
  ⟨4471200,4700899⟩,
  ⟨4470993,4700702⟩,
  ⟨4470787,4700505⟩,
  ⟨4470581,4700308⟩,
  ⟨4470375,4700111⟩,
  ⟨4470169,4699914⟩,
  ⟨4469963,4699718⟩,
  ⟨4469757,4699521⟩,
  ⟨4469551,4699325⟩
]

theorem screenB546400Block02048_02080 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02048 screenB546400Boundary02080 screenB546400Rows02048_02080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 2048 screenB546400Rows02048_02080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows02080_02112 : List CellEndpoint := [
  ⟨4469346,4699128⟩,
  ⟨4469140,4698932⟩,
  ⟨4468935,4698736⟩,
  ⟨4468729,4698539⟩,
  ⟨4468524,4698343⟩,
  ⟨4468319,4698147⟩,
  ⟨4468114,4697951⟩,
  ⟨4467909,4697756⟩,
  ⟨4467704,4697560⟩,
  ⟨4467499,4697364⟩,
  ⟨4467294,4697169⟩,
  ⟨4467090,4696973⟩,
  ⟨4466885,4696778⟩,
  ⟨4466681,4696582⟩,
  ⟨4466476,4696387⟩,
  ⟨4466272,4696192⟩,
  ⟨4466068,4695997⟩,
  ⟨4465864,4695802⟩,
  ⟨4465660,4695607⟩,
  ⟨4465456,4695412⟩,
  ⟨4465252,4695218⟩,
  ⟨4465048,4695023⟩,
  ⟨4464845,4694828⟩,
  ⟨4464641,4694634⟩,
  ⟨4464437,4694440⟩,
  ⟨4464234,4694245⟩,
  ⟨4464031,4694051⟩,
  ⟨4463828,4693857⟩,
  ⟨4463624,4693663⟩,
  ⟨4463421,4693469⟩,
  ⟨4463218,4693275⟩,
  ⟨4463016,4693081⟩
]

theorem screenB546400Block02080_02112 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02080 screenB546400Boundary02112 screenB546400Rows02080_02112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 2080 screenB546400Rows02080_02112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows02112_02144 : List CellEndpoint := [
  ⟨4462813,4692888⟩,
  ⟨4462610,4692694⟩,
  ⟨4462407,4692500⟩,
  ⟨4462205,4692307⟩,
  ⟨4462002,4692114⟩,
  ⟨4461800,4691920⟩,
  ⟨4461598,4691727⟩,
  ⟨4461396,4691534⟩,
  ⟨4461194,4691341⟩,
  ⟨4460992,4691148⟩,
  ⟨4460790,4690955⟩,
  ⟨4460588,4690762⟩,
  ⟨4460386,4690570⟩,
  ⟨4460184,4690377⟩,
  ⟨4459983,4690185⟩,
  ⟨4459781,4689992⟩,
  ⟨4459580,4689800⟩,
  ⟨4459379,4689608⟩,
  ⟨4459177,4689415⟩,
  ⟨4458976,4689223⟩,
  ⟨4458775,4689031⟩,
  ⟨4458574,4688839⟩,
  ⟨4458373,4688647⟩,
  ⟨4458173,4688456⟩,
  ⟨4457972,4688264⟩,
  ⟨4457771,4688072⟩,
  ⟨4457571,4687881⟩,
  ⟨4457370,4687689⟩,
  ⟨4457170,4687498⟩,
  ⟨4456970,4687307⟩,
  ⟨4456769,4687116⟩,
  ⟨4456569,4686924⟩
]

theorem screenB546400Block02112_02144 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02112 screenB546400Boundary02144 screenB546400Rows02112_02144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 2112 screenB546400Rows02112_02144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows02144_02176 : List CellEndpoint := [
  ⟨4456369,4686733⟩,
  ⟨4456169,4686542⟩,
  ⟨4455970,4686352⟩,
  ⟨4455770,4686161⟩,
  ⟨4455570,4685970⟩,
  ⟨4455370,4685779⟩,
  ⟨4455171,4685589⟩,
  ⟨4454972,4685398⟩,
  ⟨4454772,4685208⟩,
  ⟨4454573,4685018⟩,
  ⟨4454374,4684827⟩,
  ⟨4454175,4684637⟩,
  ⟨4453976,4684447⟩,
  ⟨4453777,4684257⟩,
  ⟨4453578,4684067⟩,
  ⟨4453379,4683878⟩,
  ⟨4453180,4683688⟩,
  ⟨4452982,4683498⟩,
  ⟨4452783,4683309⟩,
  ⟨4452585,4683119⟩,
  ⟨4452387,4682930⟩,
  ⟨4452188,4682740⟩,
  ⟨4451990,4682551⟩,
  ⟨4451792,4682362⟩,
  ⟨4451594,4682173⟩,
  ⟨4451396,4681984⟩,
  ⟨4451198,4681795⟩,
  ⟨4451001,4681606⟩,
  ⟨4450803,4681417⟩,
  ⟨4450605,4681229⟩,
  ⟨4450408,4681040⟩,
  ⟨4450210,4680851⟩
]

theorem screenB546400Block02144_02176 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02144 screenB546400Boundary02176 screenB546400Rows02144_02176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 2144 screenB546400Rows02144_02176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows02176_02208 : List CellEndpoint := [
  ⟨4450013,4680663⟩,
  ⟨4449816,4680475⟩,
  ⟨4449619,4680286⟩,
  ⟨4449421,4680098⟩,
  ⟨4449224,4679910⟩,
  ⟨4449028,4679722⟩,
  ⟨4448831,4679534⟩,
  ⟨4448634,4679346⟩,
  ⟨4448437,4679158⟩,
  ⟨4448241,4678970⟩,
  ⟨4448044,4678783⟩,
  ⟨4447848,4678595⟩,
  ⟨4447651,4678408⟩,
  ⟨4447455,4678220⟩,
  ⟨4447259,4678033⟩,
  ⟨4447063,4677846⟩,
  ⟨4446867,4677658⟩,
  ⟨4446671,4677471⟩,
  ⟨4446475,4677284⟩,
  ⟨4446279,4677097⟩,
  ⟨4446083,4676911⟩,
  ⟨4445888,4676724⟩,
  ⟨4445692,4676537⟩,
  ⟨4445497,4676350⟩,
  ⟨4445301,4676164⟩,
  ⟨4445106,4675977⟩,
  ⟨4444911,4675791⟩,
  ⟨4444716,4675605⟩,
  ⟨4444521,4675418⟩,
  ⟨4444326,4675232⟩,
  ⟨4444131,4675046⟩,
  ⟨4443936,4674860⟩
]

theorem screenB546400Block02176_02208 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02176 screenB546400Boundary02208 screenB546400Rows02176_02208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 2176 screenB546400Rows02176_02208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows02208_02240 : List CellEndpoint := [
  ⟨4443741,4674674⟩,
  ⟨4443547,4674488⟩,
  ⟨4443352,4674302⟩,
  ⟨4443157,4674117⟩,
  ⟨4442963,4673931⟩,
  ⟨4442769,4673746⟩,
  ⟨4442574,4673560⟩,
  ⟨4442380,4673375⟩,
  ⟨4442186,4673189⟩,
  ⟨4441992,4673004⟩,
  ⟨4441798,4672819⟩,
  ⟨4441604,4672634⟩,
  ⟨4441411,4672449⟩,
  ⟨4441217,4672264⟩,
  ⟨4441023,4672079⟩,
  ⟨4440830,4671894⟩,
  ⟨4440636,4671710⟩,
  ⟨4440443,4671525⟩,
  ⟨4440250,4671340⟩,
  ⟨4440056,4671156⟩,
  ⟨4439863,4670971⟩,
  ⟨4439670,4670787⟩,
  ⟨4439477,4670603⟩,
  ⟨4439284,4670419⟩,
  ⟨4439091,4670235⟩,
  ⟨4438899,4670051⟩,
  ⟨4438706,4669867⟩,
  ⟨4438513,4669683⟩,
  ⟨4438321,4669499⟩,
  ⟨4438129,4669315⟩,
  ⟨4437936,4669132⟩,
  ⟨4437744,4668948⟩
]

theorem screenB546400Block02208_02240 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02208 screenB546400Boundary02240 screenB546400Rows02208_02240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 2208 screenB546400Rows02208_02240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows02240_02272 : List CellEndpoint := [
  ⟨4437552,4668764⟩,
  ⟨4437360,4668581⟩,
  ⟨4437168,4668398⟩,
  ⟨4436976,4668214⟩,
  ⟨4436784,4668031⟩,
  ⟨4436592,4667848⟩,
  ⟨4436400,4667665⟩,
  ⟨4436208,4667482⟩,
  ⟨4436017,4667299⟩,
  ⟨4435825,4667116⟩,
  ⟨4435634,4666934⟩,
  ⟨4435443,4666751⟩,
  ⟨4435251,4666568⟩,
  ⟨4435060,4666386⟩,
  ⟨4434869,4666203⟩,
  ⟨4434678,4666021⟩,
  ⟨4434487,4665839⟩,
  ⟨4434296,4665656⟩,
  ⟨4434105,4665474⟩,
  ⟨4433915,4665292⟩,
  ⟨4433724,4665110⟩,
  ⟨4433533,4664928⟩,
  ⟨4433343,4664746⟩,
  ⟨4433153,4664565⟩,
  ⟨4432962,4664383⟩,
  ⟨4432772,4664201⟩,
  ⟨4432582,4664020⟩,
  ⟨4432392,4663838⟩,
  ⟨4432202,4663657⟩,
  ⟨4432012,4663475⟩,
  ⟨4431822,4663294⟩,
  ⟨4431632,4663113⟩
]

theorem screenB546400Block02240_02272 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02240 screenB546400Boundary02272 screenB546400Rows02240_02272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 2240 screenB546400Rows02240_02272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows02272_02304 : List CellEndpoint := [
  ⟨4431442,4662932⟩,
  ⟨4431253,4662751⟩,
  ⟨4431063,4662570⟩,
  ⟨4430873,4662389⟩,
  ⟨4430684,4662208⟩,
  ⟨4430495,4662027⟩,
  ⟨4430305,4661847⟩,
  ⟨4430116,4661666⟩,
  ⟨4429927,4661485⟩,
  ⟨4429738,4661305⟩,
  ⟨4429549,4661125⟩,
  ⟨4429360,4660944⟩,
  ⟨4429171,4660764⟩,
  ⟨4428983,4660584⟩,
  ⟨4428794,4660404⟩,
  ⟨4428605,4660224⟩,
  ⟨4428417,4660044⟩,
  ⟨4428228,4659864⟩,
  ⟨4428040,4659684⟩,
  ⟨4427852,4659504⟩,
  ⟨4427663,4659325⟩,
  ⟨4427475,4659145⟩,
  ⟨4427287,4658966⟩,
  ⟨4427099,4658786⟩,
  ⟨4426911,4658607⟩,
  ⟨4426723,4658427⟩,
  ⟨4426536,4658248⟩,
  ⟨4426348,4658069⟩,
  ⟨4426160,4657890⟩,
  ⟨4425973,4657711⟩,
  ⟨4425785,4657532⟩,
  ⟨4425598,4657353⟩
]

theorem screenB546400Block02272_02304 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02272 screenB546400Boundary02304 screenB546400Rows02272_02304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 2272 screenB546400Rows02272_02304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows02304_02336 : List CellEndpoint := [
  ⟨4425410,4657174⟩,
  ⟨4425223,4656995⟩,
  ⟨4425036,4656817⟩,
  ⟨4424849,4656638⟩,
  ⟨4424662,4656460⟩,
  ⟨4424475,4656281⟩,
  ⟨4424288,4656103⟩,
  ⟨4424101,4655925⟩,
  ⟨4423914,4655746⟩,
  ⟨4423728,4655568⟩,
  ⟨4423541,4655390⟩,
  ⟨4423355,4655212⟩,
  ⟨4423168,4655034⟩,
  ⟨4422982,4654856⟩,
  ⟨4422796,4654678⟩,
  ⟨4422609,4654501⟩,
  ⟨4422423,4654323⟩,
  ⟨4422237,4654145⟩,
  ⟨4422051,4653968⟩,
  ⟨4421865,4653790⟩,
  ⟨4421679,4653613⟩,
  ⟨4421493,4653436⟩,
  ⟨4421308,4653258⟩,
  ⟨4421122,4653081⟩,
  ⟨4420937,4652904⟩,
  ⟨4420751,4652727⟩,
  ⟨4420566,4652550⟩,
  ⟨4420380,4652373⟩,
  ⟨4420195,4652196⟩,
  ⟨4420010,4652019⟩,
  ⟨4419825,4651843⟩,
  ⟨4419640,4651666⟩
]

theorem screenB546400Block02304_02336 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02304 screenB546400Boundary02336 screenB546400Rows02304_02336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 2304 screenB546400Rows02304_02336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows02336_02368 : List CellEndpoint := [
  ⟨4419455,4651490⟩,
  ⟨4419270,4651313⟩,
  ⟨4419085,4651137⟩,
  ⟨4418900,4650960⟩,
  ⟨4418715,4650784⟩,
  ⟨4418531,4650608⟩,
  ⟨4418346,4650432⟩,
  ⟨4418162,4650256⟩,
  ⟨4417977,4650080⟩,
  ⟨4417793,4649904⟩,
  ⟨4417609,4649728⟩,
  ⟨4417424,4649552⟩,
  ⟨4417240,4649376⟩,
  ⟨4417056,4649201⟩,
  ⟨4416872,4649025⟩,
  ⟨4416688,4648849⟩,
  ⟨4416504,4648674⟩,
  ⟨4416321,4648499⟩,
  ⟨4416137,4648323⟩,
  ⟨4415953,4648148⟩,
  ⟨4415770,4647973⟩,
  ⟨4415586,4647798⟩,
  ⟨4415403,4647623⟩,
  ⟨4415219,4647448⟩,
  ⟨4415036,4647273⟩,
  ⟨4414853,4647098⟩,
  ⟨4414670,4646923⟩,
  ⟨4414487,4646748⟩,
  ⟨4414304,4646574⟩,
  ⟨4414121,4646399⟩,
  ⟨4413938,4646225⟩,
  ⟨4413755,4646050⟩
]

theorem screenB546400Block02336_02368 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02336 screenB546400Boundary02368 screenB546400Rows02336_02368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 2336 screenB546400Rows02336_02368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows02368_02400 : List CellEndpoint := [
  ⟨4413572,4645876⟩,
  ⟨4413390,4645702⟩,
  ⟨4413207,4645527⟩,
  ⟨4413025,4645353⟩,
  ⟨4412842,4645179⟩,
  ⟨4412660,4645005⟩,
  ⟨4412478,4644831⟩,
  ⟨4412295,4644657⟩,
  ⟨4412113,4644483⟩,
  ⟨4411931,4644310⟩,
  ⟨4411749,4644136⟩,
  ⟨4411567,4643962⟩,
  ⟨4411385,4643789⟩,
  ⟨4411203,4643615⟩,
  ⟨4411022,4643442⟩,
  ⟨4410840,4643268⟩,
  ⟨4410658,4643095⟩,
  ⟨4410477,4642922⟩,
  ⟨4410295,4642749⟩,
  ⟨4410114,4642576⟩,
  ⟨4409933,4642403⟩,
  ⟨4409751,4642230⟩,
  ⟨4409570,4642057⟩,
  ⟨4409389,4641884⟩,
  ⟨4409208,4641711⟩,
  ⟨4409027,4641539⟩,
  ⟨4408846,4641366⟩,
  ⟨4408665,4641193⟩,
  ⟨4408485,4641021⟩,
  ⟨4408304,4640848⟩,
  ⟨4408123,4640676⟩,
  ⟨4407943,4640504⟩
]

theorem screenB546400Block02368_02400 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02368 screenB546400Boundary02400 screenB546400Rows02368_02400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 2368 screenB546400Rows02368_02400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows02400_02432 : List CellEndpoint := [
  ⟨4407762,4640332⟩,
  ⟨4407582,4640159⟩,
  ⟨4407401,4639987⟩,
  ⟨4407221,4639815⟩,
  ⟨4407041,4639643⟩,
  ⟨4406861,4639471⟩,
  ⟨4406681,4639300⟩,
  ⟨4406501,4639128⟩,
  ⟨4406321,4638956⟩,
  ⟨4406141,4638784⟩,
  ⟨4405961,4638613⟩,
  ⟨4405781,4638441⟩,
  ⟨4405601,4638270⟩,
  ⟨4405422,4638098⟩,
  ⟨4405242,4637927⟩,
  ⟨4405063,4637756⟩,
  ⟨4404883,4637585⟩,
  ⟨4404704,4637414⟩,
  ⟨4404525,4637243⟩,
  ⟨4404346,4637072⟩,
  ⟨4404166,4636901⟩,
  ⟨4403987,4636730⟩,
  ⟨4403808,4636559⟩,
  ⟨4403629,4636388⟩,
  ⟨4403451,4636218⟩,
  ⟨4403272,4636047⟩,
  ⟨4403093,4635876⟩,
  ⟨4402914,4635706⟩,
  ⟨4402736,4635536⟩,
  ⟨4402557,4635365⟩,
  ⟨4402379,4635195⟩,
  ⟨4402200,4635025⟩
]

theorem screenB546400Block02400_02432 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02400 screenB546400Boundary02432 screenB546400Rows02400_02432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 2400 screenB546400Rows02400_02432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows02432_02464 : List CellEndpoint := [
  ⟨4402022,4634855⟩,
  ⟨4401844,4634684⟩,
  ⟨4401665,4634514⟩,
  ⟨4401487,4634344⟩,
  ⟨4401309,4634175⟩,
  ⟨4401131,4634005⟩,
  ⟨4400953,4633835⟩,
  ⟨4400775,4633665⟩,
  ⟨4400598,4633496⟩,
  ⟨4400420,4633326⟩,
  ⟨4400242,4633157⟩,
  ⟨4400065,4632987⟩,
  ⟨4399887,4632818⟩,
  ⟨4399710,4632648⟩,
  ⟨4399532,4632479⟩,
  ⟨4399355,4632310⟩,
  ⟨4399178,4632141⟩,
  ⟨4399000,4631972⟩,
  ⟨4398823,4631803⟩,
  ⟨4398646,4631634⟩,
  ⟨4398469,4631465⟩,
  ⟨4398292,4631296⟩,
  ⟨4398115,4631127⟩,
  ⟨4397938,4630959⟩,
  ⟨4397762,4630790⟩,
  ⟨4397585,4630621⟩,
  ⟨4397408,4630453⟩,
  ⟨4397232,4630285⟩,
  ⟨4397055,4630116⟩,
  ⟨4396879,4629948⟩,
  ⟨4396703,4629780⟩,
  ⟨4396526,4629611⟩
]

theorem screenB546400Block02432_02464 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02432 screenB546400Boundary02464 screenB546400Rows02432_02464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 2432 screenB546400Rows02432_02464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows02464_02496 : List CellEndpoint := [
  ⟨4396350,4629443⟩,
  ⟨4396174,4629275⟩,
  ⟨4395998,4629107⟩,
  ⟨4395822,4628939⟩,
  ⟨4395646,4628771⟩,
  ⟨4395470,4628604⟩,
  ⟨4395294,4628436⟩,
  ⟨4395118,4628268⟩,
  ⟨4394942,4628101⟩,
  ⟨4394767,4627933⟩,
  ⟨4394591,4627766⟩,
  ⟨4394416,4627598⟩,
  ⟨4394240,4627431⟩,
  ⟨4394065,4627263⟩,
  ⟨4393890,4627096⟩,
  ⟨4393714,4626929⟩,
  ⟨4393539,4626762⟩,
  ⟨4393364,4626595⟩,
  ⟨4393189,4626428⟩,
  ⟨4393014,4626261⟩,
  ⟨4392839,4626094⟩,
  ⟨4392664,4625927⟩,
  ⟨4392489,4625760⟩,
  ⟨4392314,4625594⟩,
  ⟨4392140,4625427⟩,
  ⟨4391965,4625260⟩,
  ⟨4391791,4625094⟩,
  ⟨4391616,4624928⟩,
  ⟨4391442,4624761⟩,
  ⟨4391267,4624595⟩,
  ⟨4391093,4624429⟩,
  ⟨4390919,4624262⟩
]

theorem screenB546400Block02464_02496 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02464 screenB546400Boundary02496 screenB546400Rows02464_02496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 2464 screenB546400Rows02464_02496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows02496_02528 : List CellEndpoint := [
  ⟨4390745,4624096⟩,
  ⟨4390570,4623930⟩,
  ⟨4390396,4623764⟩,
  ⟨4390222,4623598⟩,
  ⟨4390049,4623432⟩,
  ⟨4389875,4623266⟩,
  ⟨4389701,4623101⟩,
  ⟨4389527,4622935⟩,
  ⟨4389353,4622769⟩,
  ⟨4389180,4622604⟩,
  ⟨4389006,4622438⟩,
  ⟨4388833,4622273⟩,
  ⟨4388659,4622107⟩,
  ⟨4388486,4621942⟩,
  ⟨4388313,4621777⟩,
  ⟨4388140,4621611⟩,
  ⟨4387966,4621446⟩,
  ⟨4387793,4621281⟩,
  ⟨4387620,4621116⟩,
  ⟨4387447,4620951⟩,
  ⟨4387274,4620786⟩,
  ⟨4387101,4620621⟩,
  ⟨4386929,4620456⟩,
  ⟨4386756,4620292⟩,
  ⟨4386583,4620127⟩,
  ⟨4386411,4619962⟩,
  ⟨4386238,4619798⟩,
  ⟨4386066,4619633⟩,
  ⟨4385893,4619469⟩,
  ⟨4385721,4619304⟩,
  ⟨4385549,4619140⟩,
  ⟨4385376,4618976⟩
]

theorem screenB546400Block02496_02528 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02496 screenB546400Boundary02528 screenB546400Rows02496_02528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 2496 screenB546400Rows02496_02528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows02528_02560 : List CellEndpoint := [
  ⟨4385204,4618812⟩,
  ⟨4385032,4618647⟩,
  ⟨4384860,4618483⟩,
  ⟨4384688,4618319⟩,
  ⟨4384516,4618155⟩,
  ⟨4384344,4617991⟩,
  ⟨4384172,4617828⟩,
  ⟨4384001,4617664⟩,
  ⟨4383829,4617500⟩,
  ⟨4383657,4617336⟩,
  ⟨4383486,4617173⟩,
  ⟨4383314,4617009⟩,
  ⟨4383143,4616846⟩,
  ⟨4382972,4616682⟩,
  ⟨4382800,4616519⟩,
  ⟨4382629,4616355⟩,
  ⟨4382458,4616192⟩,
  ⟨4382287,4616029⟩,
  ⟨4382116,4615866⟩,
  ⟨4381945,4615703⟩,
  ⟨4381774,4615540⟩,
  ⟨4381603,4615377⟩,
  ⟨4381432,4615214⟩,
  ⟨4381261,4615051⟩,
  ⟨4381091,4614888⟩,
  ⟨4380920,4614725⟩,
  ⟨4380749,4614563⟩,
  ⟨4380579,4614400⟩,
  ⟨4380408,4614238⟩,
  ⟨4380238,4614075⟩,
  ⟨4380068,4613913⟩,
  ⟨4379897,4613750⟩
]

theorem screenB546400Block02528_02560 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02528 screenB546400Boundary02560 screenB546400Rows02528_02560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 2528 screenB546400Rows02528_02560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows02560_02592 : List CellEndpoint := [
  ⟨4379727,4613588⟩,
  ⟨4379557,4613426⟩,
  ⟨4379387,4613263⟩,
  ⟨4379217,4613101⟩,
  ⟨4379047,4612939⟩,
  ⟨4378877,4612777⟩,
  ⟨4378707,4612615⟩,
  ⟨4378537,4612453⟩,
  ⟨4378368,4612291⟩,
  ⟨4378198,4612130⟩,
  ⟨4378028,4611968⟩,
  ⟨4377859,4611806⟩,
  ⟨4377689,4611644⟩,
  ⟨4377520,4611483⟩,
  ⟨4377350,4611321⟩,
  ⟨4377181,4611160⟩,
  ⟨4377012,4610998⟩,
  ⟨4376843,4610837⟩,
  ⟨4376674,4610676⟩,
  ⟨4376504,4610515⟩,
  ⟨4376335,4610353⟩,
  ⟨4376166,4610192⟩,
  ⟨4375998,4610031⟩,
  ⟨4375829,4609870⟩,
  ⟨4375660,4609709⟩,
  ⟨4375491,4609548⟩,
  ⟨4375323,4609388⟩,
  ⟨4375154,4609227⟩,
  ⟨4374985,4609066⟩,
  ⟨4374817,4608905⟩,
  ⟨4374649,4608745⟩,
  ⟨4374480,4608584⟩
]

theorem screenB546400Block02560_02592 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02560 screenB546400Boundary02592 screenB546400Rows02560_02592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 2560 screenB546400Rows02560_02592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows02592_02624 : List CellEndpoint := [
  ⟨4374312,4608424⟩,
  ⟨4374144,4608263⟩,
  ⟨4373975,4608103⟩,
  ⟨4373807,4607943⟩,
  ⟨4373639,4607782⟩,
  ⟨4373471,4607622⟩,
  ⟨4373303,4607462⟩,
  ⟨4373135,4607302⟩,
  ⟨4372968,4607142⟩,
  ⟨4372800,4606982⟩,
  ⟨4372632,4606822⟩,
  ⟨4372464,4606662⟩,
  ⟨4372297,4606502⟩,
  ⟨4372129,4606343⟩,
  ⟨4371962,4606183⟩,
  ⟨4371794,4606023⟩,
  ⟨4371627,4605864⟩,
  ⟨4371460,4605704⟩,
  ⟨4371292,4605545⟩,
  ⟨4371125,4605385⟩,
  ⟨4370958,4605226⟩,
  ⟨4370791,4605067⟩,
  ⟨4370624,4604907⟩,
  ⟨4370457,4604748⟩,
  ⟨4370290,4604589⟩,
  ⟨4370123,4604430⟩,
  ⟨4369957,4604271⟩,
  ⟨4369790,4604112⟩,
  ⟨4369623,4603953⟩,
  ⟨4369457,4603794⟩,
  ⟨4369290,4603635⟩,
  ⟨4369123,4603476⟩
]

theorem screenB546400Block02592_02624 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02592 screenB546400Boundary02624 screenB546400Rows02592_02624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 2592 screenB546400Rows02592_02624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows02624_02656 : List CellEndpoint := [
  ⟨4368957,4603318⟩,
  ⟨4368791,4603159⟩,
  ⟨4368624,4603001⟩,
  ⟨4368458,4602842⟩,
  ⟨4368292,4602684⟩,
  ⟨4368126,4602525⟩,
  ⟨4367960,4602367⟩,
  ⟨4367794,4602208⟩,
  ⟨4367628,4602050⟩,
  ⟨4367462,4601892⟩,
  ⟨4367296,4601734⟩,
  ⟨4367130,4601576⟩,
  ⟨4366964,4601418⟩,
  ⟨4366799,4601260⟩,
  ⟨4366633,4601102⟩,
  ⟨4366467,4600944⟩,
  ⟨4366302,4600786⟩,
  ⟨4366136,4600628⟩,
  ⟨4365971,4600471⟩,
  ⟨4365806,4600313⟩,
  ⟨4365640,4600155⟩,
  ⟨4365475,4599998⟩,
  ⟨4365310,4599840⟩,
  ⟨4365145,4599683⟩,
  ⟨4364980,4599526⟩,
  ⟨4364815,4599368⟩,
  ⟨4364650,4599211⟩,
  ⟨4364485,4599054⟩,
  ⟨4364320,4598897⟩,
  ⟨4364155,4598740⟩,
  ⟨4363990,4598583⟩,
  ⟨4363826,4598426⟩
]

theorem screenB546400Block02624_02656 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02624 screenB546400Boundary02656 screenB546400Rows02624_02656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 2624 screenB546400Rows02624_02656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows02656_02688 : List CellEndpoint := [
  ⟨4363661,4598269⟩,
  ⟨4363497,4598112⟩,
  ⟨4363332,4597955⟩,
  ⟨4363168,4597798⟩,
  ⟨4363003,4597641⟩,
  ⟨4362839,4597485⟩,
  ⟨4362675,4597328⟩,
  ⟨4362510,4597171⟩,
  ⟨4362346,4597015⟩,
  ⟨4362182,4596859⟩,
  ⟨4362018,4596702⟩,
  ⟨4361854,4596546⟩,
  ⟨4361690,4596389⟩,
  ⟨4361526,4596233⟩,
  ⟨4361362,4596077⟩,
  ⟨4361199,4595921⟩,
  ⟨4361035,4595765⟩,
  ⟨4360871,4595609⟩,
  ⟨4360708,4595453⟩,
  ⟨4360544,4595297⟩,
  ⟨4360381,4595141⟩,
  ⟨4360217,4594985⟩,
  ⟨4360054,4594829⟩,
  ⟨4359890,4594674⟩,
  ⟨4359727,4594518⟩,
  ⟨4359564,4594362⟩,
  ⟨4359401,4594207⟩,
  ⟨4359238,4594051⟩,
  ⟨4359075,4593896⟩,
  ⟨4358912,4593741⟩,
  ⟨4358749,4593585⟩,
  ⟨4358586,4593430⟩
]

theorem screenB546400Block02656_02688 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02656 screenB546400Boundary02688 screenB546400Rows02656_02688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 2656 screenB546400Rows02656_02688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows02688_02720 : List CellEndpoint := [
  ⟨4358423,4593275⟩,
  ⟨4358260,4593120⟩,
  ⟨4358097,4592964⟩,
  ⟨4357935,4592809⟩,
  ⟨4357772,4592654⟩,
  ⟨4357610,4592499⟩,
  ⟨4357447,4592345⟩,
  ⟨4357285,4592190⟩,
  ⟨4357122,4592035⟩,
  ⟨4356960,4591880⟩,
  ⟨4356798,4591725⟩,
  ⟨4356635,4591571⟩,
  ⟨4356473,4591416⟩,
  ⟨4356311,4591262⟩,
  ⟨4356149,4591107⟩,
  ⟨4355987,4590953⟩,
  ⟨4355825,4590798⟩,
  ⟨4355663,4590644⟩,
  ⟨4355501,4590490⟩,
  ⟨4355339,4590335⟩,
  ⟨4355178,4590181⟩,
  ⟨4355016,4590027⟩,
  ⟨4354854,4589873⟩,
  ⟨4354693,4589719⟩,
  ⟨4354531,4589565⟩,
  ⟨4354370,4589411⟩,
  ⟨4354208,4589257⟩,
  ⟨4354047,4589103⟩,
  ⟨4353886,4588950⟩,
  ⟨4353724,4588796⟩,
  ⟨4353563,4588642⟩,
  ⟨4353402,4588489⟩
]

theorem screenB546400Block02688_02720 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02688 screenB546400Boundary02720 screenB546400Rows02688_02720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 2688 screenB546400Rows02688_02720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows02720_02752 : List CellEndpoint := [
  ⟨4353241,4588335⟩,
  ⟨4353080,4588182⟩,
  ⟨4352919,4588028⟩,
  ⟨4352758,4587875⟩,
  ⟨4352597,4587721⟩,
  ⟨4352436,4587568⟩,
  ⟨4352276,4587415⟩,
  ⟨4352115,4587262⟩,
  ⟨4351954,4587109⟩,
  ⟨4351794,4586955⟩,
  ⟨4351633,4586802⟩,
  ⟨4351473,4586649⟩,
  ⟨4351312,4586497⟩,
  ⟨4351152,4586344⟩,
  ⟨4350991,4586191⟩,
  ⟨4350831,4586038⟩,
  ⟨4350671,4585885⟩,
  ⟨4350511,4585733⟩,
  ⟨4350350,4585580⟩,
  ⟨4350190,4585427⟩,
  ⟨4350030,4585275⟩,
  ⟨4349870,4585122⟩,
  ⟨4349710,4584970⟩,
  ⟨4349551,4584818⟩,
  ⟨4349391,4584665⟩,
  ⟨4349231,4584513⟩,
  ⟨4349071,4584361⟩,
  ⟨4348912,4584209⟩,
  ⟨4348752,4584056⟩,
  ⟨4348592,4583904⟩,
  ⟨4348433,4583752⟩,
  ⟨4348274,4583600⟩
]

theorem screenB546400Block02720_02752 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02720 screenB546400Boundary02752 screenB546400Rows02720_02752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 2720 screenB546400Rows02720_02752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows02752_02784 : List CellEndpoint := [
  ⟨4348114,4583449⟩,
  ⟨4347955,4583297⟩,
  ⟨4347795,4583145⟩,
  ⟨4347636,4582993⟩,
  ⟨4347477,4582841⟩,
  ⟨4347318,4582690⟩,
  ⟨4347159,4582538⟩,
  ⟨4347000,4582386⟩,
  ⟨4346841,4582235⟩,
  ⟨4346682,4582084⟩,
  ⟨4346523,4581932⟩,
  ⟨4346364,4581781⟩,
  ⟨4346205,4581629⟩,
  ⟨4346047,4581478⟩,
  ⟨4345888,4581327⟩,
  ⟨4345729,4581176⟩,
  ⟨4345571,4581025⟩,
  ⟨4345412,4580874⟩,
  ⟨4345254,4580723⟩,
  ⟨4345096,4580572⟩,
  ⟨4344937,4580421⟩,
  ⟨4344779,4580270⟩,
  ⟨4344621,4580119⟩,
  ⟨4344462,4579968⟩,
  ⟨4344304,4579818⟩,
  ⟨4344146,4579667⟩,
  ⟨4343988,4579516⟩,
  ⟨4343830,4579366⟩,
  ⟨4343672,4579215⟩,
  ⟨4343514,4579065⟩,
  ⟨4343357,4578914⟩,
  ⟨4343199,4578764⟩
]

theorem screenB546400Block02752_02784 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02752 screenB546400Boundary02784 screenB546400Rows02752_02784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 2752 screenB546400Rows02752_02784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows02784_02816 : List CellEndpoint := [
  ⟨4343041,4578614⟩,
  ⟨4342883,4578463⟩,
  ⟨4342726,4578313⟩,
  ⟨4342568,4578163⟩,
  ⟨4342411,4578013⟩,
  ⟨4342253,4577863⟩,
  ⟨4342096,4577713⟩,
  ⟨4341938,4577563⟩,
  ⟨4341781,4577413⟩,
  ⟨4341624,4577263⟩,
  ⟨4341467,4577113⟩,
  ⟨4341309,4576963⟩,
  ⟨4341152,4576814⟩,
  ⟨4340995,4576664⟩,
  ⟨4340838,4576514⟩,
  ⟨4340681,4576365⟩,
  ⟨4340524,4576215⟩,
  ⟨4340367,4576066⟩,
  ⟨4340211,4575916⟩,
  ⟨4340054,4575767⟩,
  ⟨4339897,4575618⟩,
  ⟨4339740,4575468⟩,
  ⟨4339584,4575319⟩,
  ⟨4339427,4575170⟩,
  ⟨4339271,4575021⟩,
  ⟨4339114,4574872⟩,
  ⟨4338958,4574723⟩,
  ⟨4338802,4574574⟩,
  ⟨4338645,4574425⟩,
  ⟨4338489,4574276⟩,
  ⟨4338333,4574127⟩,
  ⟨4338177,4573978⟩
]

theorem screenB546400Block02784_02816 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02784 screenB546400Boundary02816 screenB546400Rows02784_02816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 2784 screenB546400Rows02784_02816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows02816_02848 : List CellEndpoint := [
  ⟨4338021,4573829⟩,
  ⟨4337865,4573681⟩,
  ⟨4337709,4573532⟩,
  ⟨4337553,4573383⟩,
  ⟨4337397,4573235⟩,
  ⟨4337241,4573086⟩,
  ⟨4337085,4572938⟩,
  ⟨4336929,4572789⟩,
  ⟨4336774,4572641⟩,
  ⟨4336618,4572493⟩,
  ⟨4336462,4572344⟩,
  ⟨4336307,4572196⟩,
  ⟨4336151,4572048⟩,
  ⟨4335996,4571900⟩,
  ⟨4335840,4571752⟩,
  ⟨4335685,4571604⟩,
  ⟨4335530,4571456⟩,
  ⟨4335374,4571308⟩,
  ⟨4335219,4571160⟩,
  ⟨4335064,4571012⟩,
  ⟨4334909,4570864⟩,
  ⟨4334754,4570717⟩,
  ⟨4334599,4570569⟩,
  ⟨4334444,4570421⟩,
  ⟨4334289,4570274⟩,
  ⟨4334134,4570126⟩,
  ⟨4333979,4569979⟩,
  ⟨4333825,4569831⟩,
  ⟨4333670,4569684⟩,
  ⟨4333515,4569536⟩,
  ⟨4333361,4569389⟩,
  ⟨4333206,4569242⟩
]

theorem screenB546400Block02816_02848 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02816 screenB546400Boundary02848 screenB546400Rows02816_02848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 2816 screenB546400Rows02816_02848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows02848_02880 : List CellEndpoint := [
  ⟨4333052,4569095⟩,
  ⟨4332897,4568947⟩,
  ⟨4332743,4568800⟩,
  ⟨4332588,4568653⟩,
  ⟨4332434,4568506⟩,
  ⟨4332280,4568359⟩,
  ⟨4332126,4568212⟩,
  ⟨4331971,4568065⟩,
  ⟨4331817,4567919⟩,
  ⟨4331663,4567772⟩,
  ⟨4331509,4567625⟩,
  ⟨4331355,4567478⟩,
  ⟨4331201,4567332⟩,
  ⟨4331047,4567185⟩,
  ⟨4330894,4567038⟩,
  ⟨4330740,4566892⟩,
  ⟨4330586,4566745⟩,
  ⟨4330432,4566599⟩,
  ⟨4330279,4566453⟩,
  ⟨4330125,4566306⟩,
  ⟨4329972,4566160⟩,
  ⟨4329818,4566014⟩,
  ⟨4329665,4565868⟩,
  ⟨4329511,4565722⟩,
  ⟨4329358,4565575⟩,
  ⟨4329205,4565429⟩,
  ⟨4329051,4565283⟩,
  ⟨4328898,4565137⟩,
  ⟨4328745,4564991⟩,
  ⟨4328592,4564846⟩,
  ⟨4328439,4564700⟩,
  ⟨4328286,4564554⟩
]

theorem screenB546400Block02848_02880 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02848 screenB546400Boundary02880 screenB546400Rows02848_02880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 2848 screenB546400Rows02848_02880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows02880_02912 : List CellEndpoint := [
  ⟨4328133,4564408⟩,
  ⟨4327980,4564263⟩,
  ⟨4327827,4564117⟩,
  ⟨4327674,4563971⟩,
  ⟨4327522,4563826⟩,
  ⟨4327369,4563680⟩,
  ⟨4327216,4563535⟩,
  ⟨4327064,4563390⟩,
  ⟨4326911,4563244⟩,
  ⟨4326759,4563099⟩,
  ⟨4326606,4562954⟩,
  ⟨4326454,4562808⟩,
  ⟨4326301,4562663⟩,
  ⟨4326149,4562518⟩,
  ⟨4325997,4562373⟩,
  ⟨4325844,4562228⟩,
  ⟨4325692,4562083⟩,
  ⟨4325540,4561938⟩,
  ⟨4325388,4561793⟩,
  ⟨4325236,4561648⟩,
  ⟨4325084,4561504⟩,
  ⟨4324932,4561359⟩,
  ⟨4324780,4561214⟩,
  ⟨4324628,4561069⟩,
  ⟨4324476,4560925⟩,
  ⟨4324325,4560780⟩,
  ⟨4324173,4560636⟩,
  ⟨4324021,4560491⟩,
  ⟨4323870,4560347⟩,
  ⟨4323718,4560202⟩,
  ⟨4323567,4560058⟩,
  ⟨4323415,4559914⟩
]

theorem screenB546400Block02880_02912 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02880 screenB546400Boundary02912 screenB546400Rows02880_02912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 2880 screenB546400Rows02880_02912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows02912_02944 : List CellEndpoint := [
  ⟨4323264,4559769⟩,
  ⟨4323112,4559625⟩,
  ⟨4322961,4559481⟩,
  ⟨4322810,4559337⟩,
  ⟨4322658,4559193⟩,
  ⟨4322507,4559049⟩,
  ⟨4322356,4558905⟩,
  ⟨4322205,4558761⟩,
  ⟨4322054,4558617⟩,
  ⟨4321903,4558473⟩,
  ⟨4321752,4558329⟩,
  ⟨4321601,4558186⟩,
  ⟨4321450,4558042⟩,
  ⟨4321299,4557898⟩,
  ⟨4321149,4557755⟩,
  ⟨4320998,4557611⟩,
  ⟨4320847,4557467⟩,
  ⟨4320697,4557324⟩,
  ⟨4320546,4557181⟩,
  ⟨4320395,4557037⟩,
  ⟨4320245,4556894⟩,
  ⟨4320094,4556750⟩,
  ⟨4319944,4556607⟩,
  ⟨4319794,4556464⟩,
  ⟨4319643,4556321⟩,
  ⟨4319493,4556178⟩,
  ⟨4319343,4556035⟩,
  ⟨4319193,4555892⟩,
  ⟨4319043,4555749⟩,
  ⟨4318893,4555606⟩,
  ⟨4318743,4555463⟩,
  ⟨4318593,4555320⟩
]

theorem screenB546400Block02912_02944 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02912 screenB546400Boundary02944 screenB546400Rows02912_02944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 2912 screenB546400Rows02912_02944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows02944_02976 : List CellEndpoint := [
  ⟨4318443,4555177⟩,
  ⟨4318293,4555034⟩,
  ⟨4318143,4554892⟩,
  ⟨4317993,4554749⟩,
  ⟨4317843,4554606⟩,
  ⟨4317694,4554464⟩,
  ⟨4317544,4554321⟩,
  ⟨4317394,4554179⟩,
  ⟨4317245,4554036⟩,
  ⟨4317095,4553894⟩,
  ⟨4316946,4553751⟩,
  ⟨4316796,4553609⟩,
  ⟨4316647,4553467⟩,
  ⟨4316498,4553324⟩,
  ⟨4316348,4553182⟩,
  ⟨4316199,4553040⟩,
  ⟨4316050,4552898⟩,
  ⟨4315901,4552756⟩,
  ⟨4315752,4552614⟩,
  ⟨4315603,4552472⟩,
  ⟨4315454,4552330⟩,
  ⟨4315305,4552188⟩,
  ⟨4315156,4552046⟩,
  ⟨4315007,4551904⟩,
  ⟨4314858,4551763⟩,
  ⟨4314709,4551621⟩,
  ⟨4314560,4551479⟩,
  ⟨4314412,4551338⟩,
  ⟨4314263,4551196⟩,
  ⟨4314114,4551054⟩,
  ⟨4313966,4550913⟩,
  ⟨4313817,4550771⟩
]

theorem screenB546400Block02944_02976 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02944 screenB546400Boundary02976 screenB546400Rows02944_02976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 2944 screenB546400Rows02944_02976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows02976_03008 : List CellEndpoint := [
  ⟨4313669,4550630⟩,
  ⟨4313520,4550489⟩,
  ⟨4313372,4550347⟩,
  ⟨4313224,4550206⟩,
  ⟨4313075,4550065⟩,
  ⟨4312927,4549924⟩,
  ⟨4312779,4549782⟩,
  ⟨4312631,4549641⟩,
  ⟨4312483,4549500⟩,
  ⟨4312335,4549359⟩,
  ⟨4312187,4549218⟩,
  ⟨4312039,4549077⟩,
  ⟨4311891,4548936⟩,
  ⟨4311743,4548796⟩,
  ⟨4311595,4548655⟩,
  ⟨4311447,4548514⟩,
  ⟨4311299,4548373⟩,
  ⟨4311152,4548233⟩,
  ⟨4311004,4548092⟩,
  ⟨4310856,4547951⟩,
  ⟨4310709,4547811⟩,
  ⟨4310561,4547670⟩,
  ⟨4310414,4547530⟩,
  ⟨4310266,4547389⟩,
  ⟨4310119,4547249⟩,
  ⟨4309972,4547109⟩,
  ⟨4309824,4546968⟩,
  ⟨4309677,4546828⟩,
  ⟨4309530,4546688⟩,
  ⟨4309383,4546548⟩,
  ⟨4309235,4546408⟩,
  ⟨4309088,4546268⟩
]

theorem screenB546400Block02976_03008 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02976 screenB546400Boundary03008 screenB546400Rows02976_03008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 2976 screenB546400Rows02976_03008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows03008_03040 : List CellEndpoint := [
  ⟨4308941,4546128⟩,
  ⟨4308794,4545988⟩,
  ⟨4308647,4545848⟩,
  ⟨4308500,4545708⟩,
  ⟨4308354,4545568⟩,
  ⟨4308207,4545428⟩,
  ⟨4308060,4545288⟩,
  ⟨4307913,4545148⟩,
  ⟨4307767,4545009⟩,
  ⟨4307620,4544869⟩,
  ⟨4307473,4544729⟩,
  ⟨4307327,4544590⟩,
  ⟨4307180,4544450⟩,
  ⟨4307034,4544311⟩,
  ⟨4306887,4544171⟩,
  ⟨4306741,4544032⟩,
  ⟨4306595,4543893⟩,
  ⟨4306448,4543753⟩,
  ⟨4306302,4543614⟩,
  ⟨4306156,4543475⟩,
  ⟨4306010,4543336⟩,
  ⟨4305864,4543197⟩,
  ⟨4305718,4543057⟩,
  ⟨4305572,4542918⟩,
  ⟨4305426,4542779⟩,
  ⟨4305280,4542640⟩,
  ⟨4305134,4542501⟩,
  ⟨4304988,4542363⟩,
  ⟨4304842,4542224⟩,
  ⟨4304696,4542085⟩,
  ⟨4304551,4541946⟩,
  ⟨4304405,4541807⟩
]

theorem screenB546400Block03008_03040 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03008 screenB546400Boundary03040 screenB546400Rows03008_03040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 3008 screenB546400Rows03008_03040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows03040_03072 : List CellEndpoint := [
  ⟨4304259,4541669⟩,
  ⟨4304114,4541530⟩,
  ⟨4303968,4541391⟩,
  ⟨4303823,4541253⟩,
  ⟨4303677,4541114⟩,
  ⟨4303532,4540976⟩,
  ⟨4303386,4540837⟩,
  ⟨4303241,4540699⟩,
  ⟨4303096,4540561⟩,
  ⟨4302950,4540422⟩,
  ⟨4302805,4540284⟩,
  ⟨4302660,4540146⟩,
  ⟨4302515,4540008⟩,
  ⟨4302370,4539869⟩,
  ⟨4302225,4539731⟩,
  ⟨4302080,4539593⟩,
  ⟨4301935,4539455⟩,
  ⟨4301790,4539317⟩,
  ⟨4301645,4539179⟩,
  ⟨4301500,4539041⟩,
  ⟨4301355,4538904⟩,
  ⟨4301211,4538766⟩,
  ⟨4301066,4538628⟩,
  ⟨4300921,4538490⟩,
  ⟨4300777,4538353⟩,
  ⟨4300632,4538215⟩,
  ⟨4300488,4538077⟩,
  ⟨4300343,4537940⟩,
  ⟨4300199,4537802⟩,
  ⟨4300054,4537665⟩,
  ⟨4299910,4537527⟩,
  ⟨4299766,4537390⟩
]

theorem screenB546400Block03040_03072 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03040 screenB546400Boundary03072 screenB546400Rows03040_03072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 3040 screenB546400Rows03040_03072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows02048_02112 : List CellEndpoint := screenB546400Rows02048_02080++screenB546400Rows02080_02112
theorem screenB546400Block02048_02112 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02048 screenB546400Boundary02112 screenB546400Rows02048_02112 :=
  screenB546400Block02048_02080.append screenB546400Block02080_02112

def screenB546400Rows02112_02176 : List CellEndpoint := screenB546400Rows02112_02144++screenB546400Rows02144_02176
theorem screenB546400Block02112_02176 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02112 screenB546400Boundary02176 screenB546400Rows02112_02176 :=
  screenB546400Block02112_02144.append screenB546400Block02144_02176

def screenB546400Rows02048_02176 : List CellEndpoint := screenB546400Rows02048_02112++screenB546400Rows02112_02176
theorem screenB546400Block02048_02176 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02048 screenB546400Boundary02176 screenB546400Rows02048_02176 :=
  screenB546400Block02048_02112.append screenB546400Block02112_02176

def screenB546400Rows02176_02240 : List CellEndpoint := screenB546400Rows02176_02208++screenB546400Rows02208_02240
theorem screenB546400Block02176_02240 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02176 screenB546400Boundary02240 screenB546400Rows02176_02240 :=
  screenB546400Block02176_02208.append screenB546400Block02208_02240

def screenB546400Rows02240_02304 : List CellEndpoint := screenB546400Rows02240_02272++screenB546400Rows02272_02304
theorem screenB546400Block02240_02304 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02240 screenB546400Boundary02304 screenB546400Rows02240_02304 :=
  screenB546400Block02240_02272.append screenB546400Block02272_02304

def screenB546400Rows02176_02304 : List CellEndpoint := screenB546400Rows02176_02240++screenB546400Rows02240_02304
theorem screenB546400Block02176_02304 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02176 screenB546400Boundary02304 screenB546400Rows02176_02304 :=
  screenB546400Block02176_02240.append screenB546400Block02240_02304

def screenB546400Rows02048_02304 : List CellEndpoint := screenB546400Rows02048_02176++screenB546400Rows02176_02304
theorem screenB546400Block02048_02304 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02048 screenB546400Boundary02304 screenB546400Rows02048_02304 :=
  screenB546400Block02048_02176.append screenB546400Block02176_02304

def screenB546400Rows02304_02368 : List CellEndpoint := screenB546400Rows02304_02336++screenB546400Rows02336_02368
theorem screenB546400Block02304_02368 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02304 screenB546400Boundary02368 screenB546400Rows02304_02368 :=
  screenB546400Block02304_02336.append screenB546400Block02336_02368

def screenB546400Rows02368_02432 : List CellEndpoint := screenB546400Rows02368_02400++screenB546400Rows02400_02432
theorem screenB546400Block02368_02432 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02368 screenB546400Boundary02432 screenB546400Rows02368_02432 :=
  screenB546400Block02368_02400.append screenB546400Block02400_02432

def screenB546400Rows02304_02432 : List CellEndpoint := screenB546400Rows02304_02368++screenB546400Rows02368_02432
theorem screenB546400Block02304_02432 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02304 screenB546400Boundary02432 screenB546400Rows02304_02432 :=
  screenB546400Block02304_02368.append screenB546400Block02368_02432

def screenB546400Rows02432_02496 : List CellEndpoint := screenB546400Rows02432_02464++screenB546400Rows02464_02496
theorem screenB546400Block02432_02496 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02432 screenB546400Boundary02496 screenB546400Rows02432_02496 :=
  screenB546400Block02432_02464.append screenB546400Block02464_02496

def screenB546400Rows02496_02560 : List CellEndpoint := screenB546400Rows02496_02528++screenB546400Rows02528_02560
theorem screenB546400Block02496_02560 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02496 screenB546400Boundary02560 screenB546400Rows02496_02560 :=
  screenB546400Block02496_02528.append screenB546400Block02528_02560

def screenB546400Rows02432_02560 : List CellEndpoint := screenB546400Rows02432_02496++screenB546400Rows02496_02560
theorem screenB546400Block02432_02560 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02432 screenB546400Boundary02560 screenB546400Rows02432_02560 :=
  screenB546400Block02432_02496.append screenB546400Block02496_02560

def screenB546400Rows02304_02560 : List CellEndpoint := screenB546400Rows02304_02432++screenB546400Rows02432_02560
theorem screenB546400Block02304_02560 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02304 screenB546400Boundary02560 screenB546400Rows02304_02560 :=
  screenB546400Block02304_02432.append screenB546400Block02432_02560

def screenB546400Rows02048_02560 : List CellEndpoint := screenB546400Rows02048_02304++screenB546400Rows02304_02560
theorem screenB546400Block02048_02560 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02048 screenB546400Boundary02560 screenB546400Rows02048_02560 :=
  screenB546400Block02048_02304.append screenB546400Block02304_02560

def screenB546400Rows02560_02624 : List CellEndpoint := screenB546400Rows02560_02592++screenB546400Rows02592_02624
theorem screenB546400Block02560_02624 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02560 screenB546400Boundary02624 screenB546400Rows02560_02624 :=
  screenB546400Block02560_02592.append screenB546400Block02592_02624

def screenB546400Rows02624_02688 : List CellEndpoint := screenB546400Rows02624_02656++screenB546400Rows02656_02688
theorem screenB546400Block02624_02688 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02624 screenB546400Boundary02688 screenB546400Rows02624_02688 :=
  screenB546400Block02624_02656.append screenB546400Block02656_02688

def screenB546400Rows02560_02688 : List CellEndpoint := screenB546400Rows02560_02624++screenB546400Rows02624_02688
theorem screenB546400Block02560_02688 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02560 screenB546400Boundary02688 screenB546400Rows02560_02688 :=
  screenB546400Block02560_02624.append screenB546400Block02624_02688

def screenB546400Rows02688_02752 : List CellEndpoint := screenB546400Rows02688_02720++screenB546400Rows02720_02752
theorem screenB546400Block02688_02752 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02688 screenB546400Boundary02752 screenB546400Rows02688_02752 :=
  screenB546400Block02688_02720.append screenB546400Block02720_02752

def screenB546400Rows02752_02816 : List CellEndpoint := screenB546400Rows02752_02784++screenB546400Rows02784_02816
theorem screenB546400Block02752_02816 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02752 screenB546400Boundary02816 screenB546400Rows02752_02816 :=
  screenB546400Block02752_02784.append screenB546400Block02784_02816

def screenB546400Rows02688_02816 : List CellEndpoint := screenB546400Rows02688_02752++screenB546400Rows02752_02816
theorem screenB546400Block02688_02816 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02688 screenB546400Boundary02816 screenB546400Rows02688_02816 :=
  screenB546400Block02688_02752.append screenB546400Block02752_02816

def screenB546400Rows02560_02816 : List CellEndpoint := screenB546400Rows02560_02688++screenB546400Rows02688_02816
theorem screenB546400Block02560_02816 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02560 screenB546400Boundary02816 screenB546400Rows02560_02816 :=
  screenB546400Block02560_02688.append screenB546400Block02688_02816

def screenB546400Rows02816_02880 : List CellEndpoint := screenB546400Rows02816_02848++screenB546400Rows02848_02880
theorem screenB546400Block02816_02880 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02816 screenB546400Boundary02880 screenB546400Rows02816_02880 :=
  screenB546400Block02816_02848.append screenB546400Block02848_02880

def screenB546400Rows02880_02944 : List CellEndpoint := screenB546400Rows02880_02912++screenB546400Rows02912_02944
theorem screenB546400Block02880_02944 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02880 screenB546400Boundary02944 screenB546400Rows02880_02944 :=
  screenB546400Block02880_02912.append screenB546400Block02912_02944

def screenB546400Rows02816_02944 : List CellEndpoint := screenB546400Rows02816_02880++screenB546400Rows02880_02944
theorem screenB546400Block02816_02944 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02816 screenB546400Boundary02944 screenB546400Rows02816_02944 :=
  screenB546400Block02816_02880.append screenB546400Block02880_02944

def screenB546400Rows02944_03008 : List CellEndpoint := screenB546400Rows02944_02976++screenB546400Rows02976_03008
theorem screenB546400Block02944_03008 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02944 screenB546400Boundary03008 screenB546400Rows02944_03008 :=
  screenB546400Block02944_02976.append screenB546400Block02976_03008

def screenB546400Rows03008_03072 : List CellEndpoint := screenB546400Rows03008_03040++screenB546400Rows03040_03072
theorem screenB546400Block03008_03072 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03008 screenB546400Boundary03072 screenB546400Rows03008_03072 :=
  screenB546400Block03008_03040.append screenB546400Block03040_03072

def screenB546400Rows02944_03072 : List CellEndpoint := screenB546400Rows02944_03008++screenB546400Rows03008_03072
theorem screenB546400Block02944_03072 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02944 screenB546400Boundary03072 screenB546400Rows02944_03072 :=
  screenB546400Block02944_03008.append screenB546400Block03008_03072

def screenB546400Rows02816_03072 : List CellEndpoint := screenB546400Rows02816_02944++screenB546400Rows02944_03072
theorem screenB546400Block02816_03072 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02816 screenB546400Boundary03072 screenB546400Rows02816_03072 :=
  screenB546400Block02816_02944.append screenB546400Block02944_03072

def screenB546400Rows02560_03072 : List CellEndpoint := screenB546400Rows02560_02816++screenB546400Rows02816_03072
theorem screenB546400Block02560_03072 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02560 screenB546400Boundary03072 screenB546400Rows02560_03072 :=
  screenB546400Block02560_02816.append screenB546400Block02816_03072

def screenB546400Rows02048_03072 : List CellEndpoint := screenB546400Rows02048_02560++screenB546400Rows02560_03072
theorem screenB546400Block02048_03072 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02048 screenB546400Boundary03072 screenB546400Rows02048_03072 :=
  screenB546400Block02048_02560.append screenB546400Block02560_03072

end V8.RealModel.ScreenGrid
