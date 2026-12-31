import V8Math.ScreenB536700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB536700Rows02048_02080 : List CellEndpoint := [
  ⟨4472112,4701772⟩,
  ⟨4471903,4701573⟩,
  ⟨4471695,4701374⟩,
  ⟨4471486,4701175⟩,
  ⟨4471278,4700976⟩,
  ⟨4471069,4700777⟩,
  ⟨4470861,4700578⟩,
  ⟨4470653,4700379⟩,
  ⟨4470445,4700180⟩,
  ⟨4470237,4699982⟩,
  ⟨4470030,4699783⟩,
  ⟨4469822,4699585⟩,
  ⟨4469614,4699386⟩,
  ⟨4469407,4699188⟩,
  ⟨4469199,4698990⟩,
  ⟨4468992,4698792⟩,
  ⟨4468785,4698594⟩,
  ⟨4468578,4698396⟩,
  ⟨4468370,4698198⟩,
  ⟨4468164,4698001⟩,
  ⟨4467957,4697803⟩,
  ⟨4467750,4697605⟩,
  ⟨4467543,4697408⟩,
  ⟨4467337,4697211⟩,
  ⟨4467130,4697013⟩,
  ⟨4466924,4696816⟩,
  ⟨4466717,4696619⟩,
  ⟨4466511,4696422⟩,
  ⟨4466305,4696225⟩,
  ⟨4466099,4696028⟩,
  ⟨4465893,4695831⟩,
  ⟨4465687,4695635⟩
]

theorem screenB536700Block02048_02080 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02048 screenB536700Boundary02080 screenB536700Rows02048_02080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 2048 screenB536700Rows02048_02080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows02080_02112 : List CellEndpoint := [
  ⟨4465481,4695438⟩,
  ⟨4465275,4695242⟩,
  ⟨4465070,4695045⟩,
  ⟨4464864,4694849⟩,
  ⟨4464659,4694653⟩,
  ⟨4464454,4694457⟩,
  ⟨4464248,4694261⟩,
  ⟨4464043,4694065⟩,
  ⟨4463838,4693869⟩,
  ⟨4463633,4693673⟩,
  ⟨4463428,4693477⟩,
  ⟨4463223,4693282⟩,
  ⟨4463019,4693086⟩,
  ⟨4462814,4692891⟩,
  ⟨4462609,4692695⟩,
  ⟨4462405,4692500⟩,
  ⟨4462201,4692305⟩,
  ⟨4461996,4692110⟩,
  ⟨4461792,4691915⟩,
  ⟨4461588,4691720⟩,
  ⟨4461384,4691525⟩,
  ⟨4461180,4691330⟩,
  ⟨4460976,4691135⟩,
  ⟨4460773,4690941⟩,
  ⟨4460569,4690746⟩,
  ⟨4460365,4690552⟩,
  ⟨4460162,4690357⟩,
  ⟨4459959,4690163⟩,
  ⟨4459755,4689969⟩,
  ⟨4459552,4689775⟩,
  ⟨4459349,4689581⟩,
  ⟨4459146,4689387⟩
]

theorem screenB536700Block02080_02112 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02080 screenB536700Boundary02112 screenB536700Rows02080_02112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 2080 screenB536700Rows02080_02112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows02112_02144 : List CellEndpoint := [
  ⟨4458943,4689193⟩,
  ⟨4458740,4688999⟩,
  ⟨4458537,4688806⟩,
  ⟨4458335,4688612⟩,
  ⟨4458132,4688419⟩,
  ⟨4457930,4688225⟩,
  ⟨4457727,4688032⟩,
  ⟨4457525,4687839⟩,
  ⟨4457323,4687645⟩,
  ⟨4457120,4687452⟩,
  ⟨4456918,4687259⟩,
  ⟨4456716,4687066⟩,
  ⟨4456514,4686874⟩,
  ⟨4456313,4686681⟩,
  ⟨4456111,4686488⟩,
  ⟨4455909,4686296⟩,
  ⟨4455708,4686103⟩,
  ⟨4455506,4685911⟩,
  ⟨4455305,4685718⟩,
  ⟨4455103,4685526⟩,
  ⟨4454902,4685334⟩,
  ⟨4454701,4685142⟩,
  ⟨4454500,4684950⟩,
  ⟨4454299,4684758⟩,
  ⟨4454098,4684566⟩,
  ⟨4453898,4684374⟩,
  ⟨4453697,4684183⟩,
  ⟨4453496,4683991⟩,
  ⟨4453296,4683800⟩,
  ⟨4453095,4683608⟩,
  ⟨4452895,4683417⟩,
  ⟨4452695,4683226⟩
]

theorem screenB536700Block02112_02144 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02112 screenB536700Boundary02144 screenB536700Rows02112_02144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 2112 screenB536700Rows02112_02144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows02144_02176 : List CellEndpoint := [
  ⟨4452494,4683034⟩,
  ⟨4452294,4682843⟩,
  ⟨4452094,4682652⟩,
  ⟨4451894,4682461⟩,
  ⟨4451695,4682271⟩,
  ⟨4451495,4682080⟩,
  ⟨4451295,4681889⟩,
  ⟨4451096,4681698⟩,
  ⟨4450896,4681508⟩,
  ⟨4450697,4681317⟩,
  ⟨4450497,4681127⟩,
  ⟨4450298,4680937⟩,
  ⟨4450099,4680747⟩,
  ⟨4449900,4680557⟩,
  ⟨4449701,4680366⟩,
  ⟨4449502,4680177⟩,
  ⟨4449303,4679987⟩,
  ⟨4449104,4679797⟩,
  ⟨4448906,4679607⟩,
  ⟨4448707,4679418⟩,
  ⟨4448508,4679228⟩,
  ⟨4448310,4679038⟩,
  ⟨4448112,4678849⟩,
  ⟨4447913,4678660⟩,
  ⟨4447715,4678471⟩,
  ⟨4447517,4678281⟩,
  ⟨4447319,4678092⟩,
  ⟨4447121,4677903⟩,
  ⟨4446923,4677714⟩,
  ⟨4446726,4677526⟩,
  ⟨4446528,4677337⟩,
  ⟨4446330,4677148⟩
]

theorem screenB536700Block02144_02176 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02144 screenB536700Boundary02176 screenB536700Rows02144_02176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 2144 screenB536700Rows02144_02176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows02176_02208 : List CellEndpoint := [
  ⟨4446133,4676960⟩,
  ⟨4445936,4676771⟩,
  ⟨4445738,4676583⟩,
  ⟨4445541,4676394⟩,
  ⟨4445344,4676206⟩,
  ⟨4445147,4676018⟩,
  ⟨4444950,4675830⟩,
  ⟨4444753,4675642⟩,
  ⟨4444556,4675454⟩,
  ⟨4444359,4675266⟩,
  ⟨4444163,4675078⟩,
  ⟨4443966,4674890⟩,
  ⟨4443769,4674703⟩,
  ⟨4443573,4674515⟩,
  ⟨4443377,4674328⟩,
  ⟨4443180,4674140⟩,
  ⟨4442984,4673953⟩,
  ⟨4442788,4673766⟩,
  ⟨4442592,4673578⟩,
  ⟨4442396,4673391⟩,
  ⟨4442200,4673204⟩,
  ⟨4442004,4673017⟩,
  ⟨4441809,4672831⟩,
  ⟨4441613,4672644⟩,
  ⟨4441418,4672457⟩,
  ⟨4441222,4672270⟩,
  ⟨4441027,4672084⟩,
  ⟨4440831,4671897⟩,
  ⟨4440636,4671711⟩,
  ⟨4440441,4671525⟩,
  ⟨4440246,4671339⟩,
  ⟨4440051,4671152⟩
]

theorem screenB536700Block02176_02208 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02176 screenB536700Boundary02208 screenB536700Rows02176_02208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 2176 screenB536700Rows02176_02208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows02208_02240 : List CellEndpoint := [
  ⟨4439856,4670966⟩,
  ⟨4439661,4670780⟩,
  ⟨4439467,4670594⟩,
  ⟨4439272,4670409⟩,
  ⟨4439077,4670223⟩,
  ⟨4438883,4670037⟩,
  ⟨4438689,4669851⟩,
  ⟨4438494,4669666⟩,
  ⟨4438300,4669480⟩,
  ⟨4438106,4669295⟩,
  ⟨4437912,4669110⟩,
  ⟨4437718,4668925⟩,
  ⟨4437524,4668739⟩,
  ⟨4437330,4668554⟩,
  ⟨4437136,4668369⟩,
  ⟨4436942,4668184⟩,
  ⟨4436749,4668000⟩,
  ⟨4436555,4667815⟩,
  ⟨4436362,4667630⟩,
  ⟨4436168,4667445⟩,
  ⟨4435975,4667261⟩,
  ⟨4435782,4667076⟩,
  ⟨4435589,4666892⟩,
  ⟨4435396,4666708⟩,
  ⟨4435203,4666524⟩,
  ⟨4435010,4666339⟩,
  ⟨4434817,4666155⟩,
  ⟨4434624,4665971⟩,
  ⟨4434432,4665787⟩,
  ⟨4434239,4665603⟩,
  ⟨4434046,4665420⟩,
  ⟨4433854,4665236⟩
]

theorem screenB536700Block02208_02240 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02208 screenB536700Boundary02240 screenB536700Rows02208_02240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 2208 screenB536700Rows02208_02240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows02240_02272 : List CellEndpoint := [
  ⟨4433662,4665052⟩,
  ⟨4433469,4664869⟩,
  ⟨4433277,4664685⟩,
  ⟨4433085,4664502⟩,
  ⟨4432893,4664319⟩,
  ⟨4432701,4664135⟩,
  ⟨4432509,4663952⟩,
  ⟨4432317,4663769⟩,
  ⟨4432126,4663586⟩,
  ⟨4431934,4663403⟩,
  ⟨4431742,4663220⟩,
  ⟨4431551,4663037⟩,
  ⟨4431360,4662855⟩,
  ⟨4431168,4662672⟩,
  ⟨4430977,4662489⟩,
  ⟨4430786,4662307⟩,
  ⟨4430595,4662124⟩,
  ⟨4430404,4661942⟩,
  ⟨4430213,4661760⟩,
  ⟨4430022,4661578⟩,
  ⟨4429831,4661395⟩,
  ⟨4429640,4661213⟩,
  ⟨4429450,4661031⟩,
  ⟨4429259,4660849⟩,
  ⟨4429068,4660668⟩,
  ⟨4428878,4660486⟩,
  ⟨4428688,4660304⟩,
  ⟨4428497,4660122⟩,
  ⟨4428307,4659941⟩,
  ⟨4428117,4659759⟩,
  ⟨4427927,4659578⟩,
  ⟨4427737,4659397⟩
]

theorem screenB536700Block02240_02272 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02240 screenB536700Boundary02272 screenB536700Rows02240_02272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 2240 screenB536700Rows02240_02272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows02272_02304 : List CellEndpoint := [
  ⟨4427547,4659215⟩,
  ⟨4427357,4659034⟩,
  ⟨4427168,4658853⟩,
  ⟨4426978,4658672⟩,
  ⟨4426788,4658491⟩,
  ⟨4426599,4658310⟩,
  ⟨4426410,4658129⟩,
  ⟨4426220,4657949⟩,
  ⟨4426031,4657768⟩,
  ⟨4425842,4657587⟩,
  ⟨4425653,4657407⟩,
  ⟨4425463,4657226⟩,
  ⟨4425275,4657046⟩,
  ⟨4425086,4656866⟩,
  ⟨4424897,4656685⟩,
  ⟨4424708,4656505⟩,
  ⟨4424519,4656325⟩,
  ⟨4424331,4656145⟩,
  ⟨4424142,4655965⟩,
  ⟨4423954,4655785⟩,
  ⟨4423765,4655606⟩,
  ⟨4423577,4655426⟩,
  ⟨4423389,4655246⟩,
  ⟨4423201,4655067⟩,
  ⟨4423013,4654887⟩,
  ⟨4422825,4654708⟩,
  ⟨4422637,4654528⟩,
  ⟨4422449,4654349⟩,
  ⟨4422261,4654170⟩,
  ⟨4422073,4653991⟩,
  ⟨4421886,4653812⟩,
  ⟨4421698,4653632⟩
]

theorem screenB536700Block02272_02304 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02272 screenB536700Boundary02304 screenB536700Rows02272_02304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 2272 screenB536700Rows02272_02304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows02304_02336 : List CellEndpoint := [
  ⟨4421511,4653454⟩,
  ⟨4421323,4653275⟩,
  ⟨4421136,4653096⟩,
  ⟨4420949,4652917⟩,
  ⟨4420761,4652738⟩,
  ⟨4420574,4652560⟩,
  ⟨4420387,4652381⟩,
  ⟨4420200,4652203⟩,
  ⟨4420013,4652025⟩,
  ⟨4419827,4651846⟩,
  ⟨4419640,4651668⟩,
  ⟨4419453,4651490⟩,
  ⟨4419267,4651312⟩,
  ⟨4419080,4651134⟩,
  ⟨4418894,4650956⟩,
  ⟨4418707,4650778⟩,
  ⟨4418521,4650600⟩,
  ⟨4418335,4650422⟩,
  ⟨4418149,4650245⟩,
  ⟨4417962,4650067⟩,
  ⟨4417776,4649890⟩,
  ⟨4417591,4649712⟩,
  ⟨4417405,4649535⟩,
  ⟨4417219,4649357⟩,
  ⟨4417033,4649180⟩,
  ⟨4416847,4649003⟩,
  ⟨4416662,4648826⟩,
  ⟨4416476,4648649⟩,
  ⟨4416291,4648472⟩,
  ⟨4416106,4648295⟩,
  ⟨4415920,4648118⟩,
  ⟨4415735,4647941⟩
]

theorem screenB536700Block02304_02336 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02304 screenB536700Boundary02336 screenB536700Rows02304_02336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 2304 screenB536700Rows02304_02336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows02336_02368 : List CellEndpoint := [
  ⟨4415550,4647765⟩,
  ⟨4415365,4647588⟩,
  ⟨4415180,4647412⟩,
  ⟨4414995,4647235⟩,
  ⟨4414810,4647059⟩,
  ⟨4414625,4646882⟩,
  ⟨4414441,4646706⟩,
  ⟨4414256,4646530⟩,
  ⟨4414071,4646354⟩,
  ⟨4413887,4646178⟩,
  ⟨4413702,4646002⟩,
  ⟨4413518,4645826⟩,
  ⟨4413334,4645650⟩,
  ⟨4413150,4645474⟩,
  ⟨4412965,4645298⟩,
  ⟨4412781,4645123⟩,
  ⟨4412597,4644947⟩,
  ⟨4412413,4644772⟩,
  ⟨4412230,4644596⟩,
  ⟨4412046,4644421⟩,
  ⟨4411862,4644245⟩,
  ⟨4411678,4644070⟩,
  ⟨4411495,4643895⟩,
  ⟨4411311,4643720⟩,
  ⟨4411128,4643545⟩,
  ⟨4410945,4643370⟩,
  ⟨4410761,4643195⟩,
  ⟨4410578,4643020⟩,
  ⟨4410395,4642845⟩,
  ⟨4410212,4642671⟩,
  ⟨4410029,4642496⟩,
  ⟨4409846,4642321⟩
]

theorem screenB536700Block02336_02368 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02336 screenB536700Boundary02368 screenB536700Rows02336_02368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 2336 screenB536700Rows02336_02368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows02368_02400 : List CellEndpoint := [
  ⟨4409663,4642147⟩,
  ⟨4409480,4641972⟩,
  ⟨4409297,4641798⟩,
  ⟨4409115,4641624⟩,
  ⟨4408932,4641450⟩,
  ⟨4408750,4641275⟩,
  ⟨4408567,4641101⟩,
  ⟨4408385,4640927⟩,
  ⟨4408203,4640753⟩,
  ⟨4408020,4640579⟩,
  ⟨4407838,4640406⟩,
  ⟨4407656,4640232⟩,
  ⟨4407474,4640058⟩,
  ⟨4407292,4639885⟩,
  ⟨4407110,4639711⟩,
  ⟨4406928,4639538⟩,
  ⟨4406747,4639364⟩,
  ⟨4406565,4639191⟩,
  ⟨4406383,4639017⟩,
  ⟨4406202,4638844⟩,
  ⟨4406020,4638671⟩,
  ⟨4405839,4638498⟩,
  ⟨4405658,4638325⟩,
  ⟨4405476,4638152⟩,
  ⟨4405295,4637979⟩,
  ⟨4405114,4637806⟩,
  ⟨4404933,4637634⟩,
  ⟨4404752,4637461⟩,
  ⟨4404571,4637288⟩,
  ⟨4404390,4637116⟩,
  ⟨4404209,4636943⟩,
  ⟨4404029,4636771⟩
]

theorem screenB536700Block02368_02400 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02368 screenB536700Boundary02400 screenB536700Rows02368_02400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 2368 screenB536700Rows02368_02400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows02400_02432 : List CellEndpoint := [
  ⟨4403848,4636598⟩,
  ⟨4403667,4636426⟩,
  ⟨4403487,4636254⟩,
  ⟨4403306,4636082⟩,
  ⟨4403126,4635910⟩,
  ⟨4402946,4635738⟩,
  ⟨4402766,4635566⟩,
  ⟨4402585,4635394⟩,
  ⟨4402405,4635222⟩,
  ⟨4402225,4635050⟩,
  ⟨4402045,4634878⟩,
  ⟨4401865,4634707⟩,
  ⟨4401686,4634535⟩,
  ⟨4401506,4634364⟩,
  ⟨4401326,4634192⟩,
  ⟨4401146,4634021⟩,
  ⟨4400967,4633850⟩,
  ⟨4400787,4633678⟩,
  ⟨4400608,4633507⟩,
  ⟨4400429,4633336⟩,
  ⟨4400249,4633165⟩,
  ⟨4400070,4632994⟩,
  ⟨4399891,4632823⟩,
  ⟨4399712,4632652⟩,
  ⟨4399533,4632481⟩,
  ⟨4399354,4632311⟩,
  ⟨4399175,4632140⟩,
  ⟨4398996,4631969⟩,
  ⟨4398817,4631799⟩,
  ⟨4398639,4631628⟩,
  ⟨4398460,4631458⟩,
  ⟨4398282,4631288⟩
]

theorem screenB536700Block02400_02432 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02400 screenB536700Boundary02432 screenB536700Rows02400_02432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 2400 screenB536700Rows02400_02432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows02432_02464 : List CellEndpoint := [
  ⟨4398103,4631117⟩,
  ⟨4397925,4630947⟩,
  ⟨4397746,4630777⟩,
  ⟨4397568,4630607⟩,
  ⟨4397390,4630437⟩,
  ⟨4397212,4630267⟩,
  ⟨4397034,4630097⟩,
  ⟨4396856,4629927⟩,
  ⟨4396678,4629757⟩,
  ⟨4396500,4629588⟩,
  ⟨4396322,4629418⟩,
  ⟨4396144,4629249⟩,
  ⟨4395966,4629079⟩,
  ⟨4395789,4628910⟩,
  ⟨4395611,4628740⟩,
  ⟨4395434,4628571⟩,
  ⟨4395256,4628402⟩,
  ⟨4395079,4628232⟩,
  ⟨4394902,4628063⟩,
  ⟨4394725,4627894⟩,
  ⟨4394547,4627725⟩,
  ⟨4394370,4627556⟩,
  ⟨4394193,4627387⟩,
  ⟨4394016,4627219⟩,
  ⟨4393839,4627050⟩,
  ⟨4393663,4626881⟩,
  ⟨4393486,4626713⟩,
  ⟨4393309,4626544⟩,
  ⟨4393132,4626375⟩,
  ⟨4392956,4626207⟩,
  ⟨4392779,4626039⟩,
  ⟨4392603,4625870⟩
]

theorem screenB536700Block02432_02464 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02432 screenB536700Boundary02464 screenB536700Rows02432_02464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 2432 screenB536700Rows02432_02464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows02464_02496 : List CellEndpoint := [
  ⟨4392427,4625702⟩,
  ⟨4392250,4625534⟩,
  ⟨4392074,4625366⟩,
  ⟨4391898,4625198⟩,
  ⟨4391722,4625030⟩,
  ⟨4391546,4624862⟩,
  ⟨4391370,4624694⟩,
  ⟨4391194,4624526⟩,
  ⟨4391018,4624358⟩,
  ⟨4390842,4624191⟩,
  ⟨4390666,4624023⟩,
  ⟨4390491,4623855⟩,
  ⟨4390315,4623688⟩,
  ⟨4390140,4623521⟩,
  ⟨4389964,4623353⟩,
  ⟨4389789,4623186⟩,
  ⟨4389613,4623019⟩,
  ⟨4389438,4622851⟩,
  ⟨4389263,4622684⟩,
  ⟨4389088,4622517⟩,
  ⟨4388913,4622350⟩,
  ⟨4388738,4622183⟩,
  ⟨4388563,4622016⟩,
  ⟨4388388,4621850⟩,
  ⟨4388213,4621683⟩,
  ⟨4388038,4621516⟩,
  ⟨4387863,4621349⟩,
  ⟨4387689,4621183⟩,
  ⟨4387514,4621016⟩,
  ⟨4387340,4620850⟩,
  ⟨4387165,4620684⟩,
  ⟨4386991,4620517⟩
]

theorem screenB536700Block02464_02496 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02464 screenB536700Boundary02496 screenB536700Rows02464_02496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 2464 screenB536700Rows02464_02496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows02496_02528 : List CellEndpoint := [
  ⟨4386817,4620351⟩,
  ⟨4386642,4620185⟩,
  ⟨4386468,4620019⟩,
  ⟨4386294,4619852⟩,
  ⟨4386120,4619686⟩,
  ⟨4385946,4619521⟩,
  ⟨4385772,4619355⟩,
  ⟨4385598,4619189⟩,
  ⟨4385424,4619023⟩,
  ⟨4385251,4618857⟩,
  ⟨4385077,4618692⟩,
  ⟨4384903,4618526⟩,
  ⟨4384730,4618360⟩,
  ⟨4384556,4618195⟩,
  ⟨4384383,4618030⟩,
  ⟨4384209,4617864⟩,
  ⟨4384036,4617699⟩,
  ⟨4383863,4617534⟩,
  ⟨4383690,4617368⟩,
  ⟨4383516,4617203⟩,
  ⟨4383343,4617038⟩,
  ⟨4383170,4616873⟩,
  ⟨4382997,4616708⟩,
  ⟨4382825,4616544⟩,
  ⟨4382652,4616379⟩,
  ⟨4382479,4616214⟩,
  ⟨4382306,4616049⟩,
  ⟨4382134,4615885⟩,
  ⟨4381961,4615720⟩,
  ⟨4381789,4615556⟩,
  ⟨4381616,4615391⟩,
  ⟨4381444,4615227⟩
]

theorem screenB536700Block02496_02528 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02496 screenB536700Boundary02528 screenB536700Rows02496_02528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 2496 screenB536700Rows02496_02528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows02528_02560 : List CellEndpoint := [
  ⟨4381272,4615062⟩,
  ⟨4381099,4614898⟩,
  ⟨4380927,4614734⟩,
  ⟨4380755,4614570⟩,
  ⟨4380583,4614406⟩,
  ⟨4380411,4614242⟩,
  ⟨4380239,4614078⟩,
  ⟨4380067,4613914⟩,
  ⟨4379895,4613750⟩,
  ⟨4379724,4613586⟩,
  ⟨4379552,4613422⟩,
  ⟨4379380,4613259⟩,
  ⟨4379209,4613095⟩,
  ⟨4379037,4612931⟩,
  ⟨4378866,4612768⟩,
  ⟨4378694,4612604⟩,
  ⟨4378523,4612441⟩,
  ⟨4378352,4612278⟩,
  ⟨4378180,4612114⟩,
  ⟨4378009,4611951⟩,
  ⟨4377838,4611788⟩,
  ⟨4377667,4611625⟩,
  ⟨4377496,4611462⟩,
  ⟨4377325,4611299⟩,
  ⟨4377155,4611136⟩,
  ⟨4376984,4610973⟩,
  ⟨4376813,4610810⟩,
  ⟨4376642,4610648⟩,
  ⟨4376472,4610485⟩,
  ⟨4376301,4610322⟩,
  ⟨4376131,4610160⟩,
  ⟨4375960,4609997⟩
]

theorem screenB536700Block02528_02560 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02528 screenB536700Boundary02560 screenB536700Rows02528_02560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 2528 screenB536700Rows02528_02560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows02560_02592 : List CellEndpoint := [
  ⟨4375790,4609835⟩,
  ⟨4375620,4609672⟩,
  ⟨4375449,4609510⟩,
  ⟨4375279,4609348⟩,
  ⟨4375109,4609186⟩,
  ⟨4374939,4609023⟩,
  ⟨4374769,4608861⟩,
  ⟨4374599,4608699⟩,
  ⟨4374429,4608537⟩,
  ⟨4374260,4608375⟩,
  ⟨4374090,4608213⟩,
  ⟨4373920,4608052⟩,
  ⟨4373750,4607890⟩,
  ⟨4373581,4607728⟩,
  ⟨4373411,4607567⟩,
  ⟨4373242,4607405⟩,
  ⟨4373073,4607243⟩,
  ⟨4372903,4607082⟩,
  ⟨4372734,4606921⟩,
  ⟨4372565,4606759⟩,
  ⟨4372396,4606598⟩,
  ⟨4372226,4606437⟩,
  ⟨4372057,4606275⟩,
  ⟨4371888,4606114⟩,
  ⟨4371720,4605953⟩,
  ⟨4371551,4605792⟩,
  ⟨4371382,4605631⟩,
  ⟨4371213,4605470⟩,
  ⟨4371044,4605310⟩,
  ⟨4370876,4605149⟩,
  ⟨4370707,4604988⟩,
  ⟨4370539,4604827⟩
]

theorem screenB536700Block02560_02592 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02560 screenB536700Boundary02592 screenB536700Rows02560_02592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 2560 screenB536700Rows02560_02592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows02592_02624 : List CellEndpoint := [
  ⟨4370370,4604667⟩,
  ⟨4370202,4604506⟩,
  ⟨4370034,4604346⟩,
  ⟨4369865,4604185⟩,
  ⟨4369697,4604025⟩,
  ⟨4369529,4603865⟩,
  ⟨4369361,4603704⟩,
  ⟨4369193,4603544⟩,
  ⟨4369025,4603384⟩,
  ⟨4368857,4603224⟩,
  ⟨4368689,4603064⟩,
  ⟨4368521,4602904⟩,
  ⟨4368354,4602744⟩,
  ⟨4368186,4602584⟩,
  ⟨4368018,4602424⟩,
  ⟨4367851,4602264⟩,
  ⟨4367683,4602105⟩,
  ⟨4367516,4601945⟩,
  ⟨4367348,4601785⟩,
  ⟨4367181,4601626⟩,
  ⟨4367014,4601466⟩,
  ⟨4366847,4601307⟩,
  ⟨4366679,4601148⟩,
  ⟨4366512,4600988⟩,
  ⟨4366345,4600829⟩,
  ⟨4366178,4600670⟩,
  ⟨4366011,4600511⟩,
  ⟨4365845,4600352⟩,
  ⟨4365678,4600193⟩,
  ⟨4365511,4600034⟩,
  ⟨4365344,4599875⟩,
  ⟨4365178,4599716⟩
]

theorem screenB536700Block02592_02624 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02592 screenB536700Boundary02624 screenB536700Rows02592_02624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 2592 screenB536700Rows02592_02624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows02624_02656 : List CellEndpoint := [
  ⟨4365011,4599557⟩,
  ⟨4364845,4599398⟩,
  ⟨4364678,4599239⟩,
  ⟨4364512,4599081⟩,
  ⟨4364345,4598922⟩,
  ⟨4364179,4598764⟩,
  ⟨4364013,4598605⟩,
  ⟨4363847,4598447⟩,
  ⟨4363681,4598288⟩,
  ⟨4363514,4598130⟩,
  ⟨4363348,4597972⟩,
  ⟨4363183,4597814⟩,
  ⟨4363017,4597655⟩,
  ⟨4362851,4597497⟩,
  ⟨4362685,4597339⟩,
  ⟨4362519,4597181⟩,
  ⟨4362354,4597023⟩,
  ⟨4362188,4596866⟩,
  ⟨4362022,4596708⟩,
  ⟨4361857,4596550⟩,
  ⟨4361692,4596392⟩,
  ⟨4361526,4596235⟩,
  ⟨4361361,4596077⟩,
  ⟨4361196,4595919⟩,
  ⟨4361030,4595762⟩,
  ⟨4360865,4595604⟩,
  ⟨4360700,4595447⟩,
  ⟨4360535,4595290⟩,
  ⟨4360370,4595132⟩,
  ⟨4360205,4594975⟩,
  ⟨4360040,4594818⟩,
  ⟨4359876,4594661⟩
]

theorem screenB536700Block02624_02656 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02624 screenB536700Boundary02656 screenB536700Rows02624_02656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 2624 screenB536700Rows02624_02656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows02656_02688 : List CellEndpoint := [
  ⟨4359711,4594504⟩,
  ⟨4359546,4594347⟩,
  ⟨4359381,4594190⟩,
  ⟨4359217,4594033⟩,
  ⟨4359052,4593876⟩,
  ⟨4358888,4593719⟩,
  ⟨4358723,4593563⟩,
  ⟨4358559,4593406⟩,
  ⟨4358395,4593249⟩,
  ⟨4358231,4593093⟩,
  ⟨4358066,4592936⟩,
  ⟨4357902,4592780⟩,
  ⟨4357738,4592623⟩,
  ⟨4357574,4592467⟩,
  ⟨4357410,4592311⟩,
  ⟨4357246,4592154⟩,
  ⟨4357082,4591998⟩,
  ⟨4356919,4591842⟩,
  ⟨4356755,4591686⟩,
  ⟨4356591,4591530⟩,
  ⟨4356428,4591374⟩,
  ⟨4356264,4591218⟩,
  ⟨4356100,4591062⟩,
  ⟨4355937,4590906⟩,
  ⟨4355774,4590751⟩,
  ⟨4355610,4590595⟩,
  ⟨4355447,4590439⟩,
  ⟨4355284,4590284⟩,
  ⟨4355120,4590128⟩,
  ⟨4354957,4589973⟩,
  ⟨4354794,4589817⟩,
  ⟨4354631,4589662⟩
]

theorem screenB536700Block02656_02688 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02656 screenB536700Boundary02688 screenB536700Rows02656_02688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 2656 screenB536700Rows02656_02688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows02688_02720 : List CellEndpoint := [
  ⟨4354468,4589506⟩,
  ⟨4354305,4589351⟩,
  ⟨4354142,4589196⟩,
  ⟨4353980,4589041⟩,
  ⟨4353817,4588885⟩,
  ⟨4353654,4588730⟩,
  ⟨4353492,4588575⟩,
  ⟨4353329,4588420⟩,
  ⟨4353166,4588265⟩,
  ⟨4353004,4588111⟩,
  ⟨4352842,4587956⟩,
  ⟨4352679,4587801⟩,
  ⟨4352517,4587646⟩,
  ⟨4352355,4587492⟩,
  ⟨4352192,4587337⟩,
  ⟨4352030,4587182⟩,
  ⟨4351868,4587028⟩,
  ⟨4351706,4586874⟩,
  ⟨4351544,4586719⟩,
  ⟨4351382,4586565⟩,
  ⟨4351220,4586410⟩,
  ⟨4351058,4586256⟩,
  ⟨4350897,4586102⟩,
  ⟨4350735,4585948⟩,
  ⟨4350573,4585794⟩,
  ⟨4350412,4585640⟩,
  ⟨4350250,4585486⟩,
  ⟨4350089,4585332⟩,
  ⟨4349927,4585178⟩,
  ⟨4349766,4585024⟩,
  ⟨4349604,4584870⟩,
  ⟨4349443,4584717⟩
]

theorem screenB536700Block02688_02720 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02688 screenB536700Boundary02720 screenB536700Rows02688_02720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 2688 screenB536700Rows02688_02720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows02720_02752 : List CellEndpoint := [
  ⟨4349282,4584563⟩,
  ⟨4349121,4584409⟩,
  ⟨4348960,4584256⟩,
  ⟨4348799,4584102⟩,
  ⟨4348638,4583949⟩,
  ⟨4348477,4583795⟩,
  ⟨4348316,4583642⟩,
  ⟨4348155,4583489⟩,
  ⟨4347994,4583335⟩,
  ⟨4347833,4583182⟩,
  ⟨4347673,4583029⟩,
  ⟨4347512,4582876⟩,
  ⟨4347351,4582723⟩,
  ⟨4347191,4582570⟩,
  ⟨4347030,4582417⟩,
  ⟨4346870,4582264⟩,
  ⟨4346710,4582111⟩,
  ⟨4346549,4581958⟩,
  ⟨4346389,4581806⟩,
  ⟨4346229,4581653⟩,
  ⟨4346069,4581500⟩,
  ⟨4345909,4581348⟩,
  ⟨4345748,4581195⟩,
  ⟨4345588,4581043⟩,
  ⟨4345429,4580890⟩,
  ⟨4345269,4580738⟩,
  ⟨4345109,4580586⟩,
  ⟨4344949,4580433⟩,
  ⟨4344789,4580281⟩,
  ⟨4344630,4580129⟩,
  ⟨4344470,4579977⟩,
  ⟨4344310,4579825⟩
]

theorem screenB536700Block02720_02752 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02720 screenB536700Boundary02752 screenB536700Rows02720_02752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 2720 screenB536700Rows02720_02752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows02752_02784 : List CellEndpoint := [
  ⟨4344151,4579673⟩,
  ⟨4343991,4579521⟩,
  ⟨4343832,4579369⟩,
  ⟨4343673,4579217⟩,
  ⟨4343513,4579065⟩,
  ⟨4343354,4578913⟩,
  ⟨4343195,4578761⟩,
  ⟨4343036,4578610⟩,
  ⟨4342876,4578458⟩,
  ⟨4342717,4578307⟩,
  ⟨4342558,4578155⟩,
  ⟨4342399,4578004⟩,
  ⟨4342241,4577852⟩,
  ⟨4342082,4577701⟩,
  ⟨4341923,4577549⟩,
  ⟨4341764,4577398⟩,
  ⟨4341605,4577247⟩,
  ⟨4341447,4577096⟩,
  ⟨4341288,4576945⟩,
  ⟨4341130,4576794⟩,
  ⟨4340971,4576643⟩,
  ⟨4340813,4576492⟩,
  ⟨4340654,4576341⟩,
  ⟨4340496,4576190⟩,
  ⟨4340338,4576039⟩,
  ⟨4340180,4575888⟩,
  ⟨4340021,4575737⟩,
  ⟨4339863,4575587⟩,
  ⟨4339705,4575436⟩,
  ⟨4339547,4575285⟩,
  ⟨4339389,4575135⟩,
  ⟨4339231,4574984⟩
]

theorem screenB536700Block02752_02784 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02752 screenB536700Boundary02784 screenB536700Rows02752_02784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 2752 screenB536700Rows02752_02784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows02784_02816 : List CellEndpoint := [
  ⟨4339073,4574834⟩,
  ⟨4338916,4574684⟩,
  ⟨4338758,4574533⟩,
  ⟨4338600,4574383⟩,
  ⟨4338443,4574233⟩,
  ⟨4338285,4574083⟩,
  ⟨4338127,4573932⟩,
  ⟨4337970,4573782⟩,
  ⟨4337812,4573632⟩,
  ⟨4337655,4573482⟩,
  ⟨4337498,4573332⟩,
  ⟨4337340,4573183⟩,
  ⟨4337183,4573033⟩,
  ⟨4337026,4572883⟩,
  ⟨4336869,4572733⟩,
  ⟨4336712,4572583⟩,
  ⟨4336555,4572434⟩,
  ⟨4336398,4572284⟩,
  ⟨4336241,4572135⟩,
  ⟨4336084,4571985⟩,
  ⟨4335927,4571836⟩,
  ⟨4335770,4571686⟩,
  ⟨4335613,4571537⟩,
  ⟨4335457,4571388⟩,
  ⟨4335300,4571238⟩,
  ⟨4335144,4571089⟩,
  ⟨4334987,4570940⟩,
  ⟨4334831,4570791⟩,
  ⟨4334674,4570642⟩,
  ⟨4334518,4570493⟩,
  ⟨4334361,4570344⟩,
  ⟨4334205,4570195⟩
]

theorem screenB536700Block02784_02816 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02784 screenB536700Boundary02816 screenB536700Rows02784_02816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 2784 screenB536700Rows02784_02816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows02816_02848 : List CellEndpoint := [
  ⟨4334049,4570046⟩,
  ⟨4333893,4569897⟩,
  ⟨4333737,4569749⟩,
  ⟨4333580,4569600⟩,
  ⟨4333424,4569451⟩,
  ⟨4333268,4569303⟩,
  ⟨4333112,4569154⟩,
  ⟨4332957,4569005⟩,
  ⟨4332801,4568857⟩,
  ⟨4332645,4568709⟩,
  ⟨4332489,4568560⟩,
  ⟨4332334,4568412⟩,
  ⟨4332178,4568264⟩,
  ⟨4332022,4568115⟩,
  ⟨4331867,4567967⟩,
  ⟨4331711,4567819⟩,
  ⟨4331556,4567671⟩,
  ⟨4331400,4567523⟩,
  ⟨4331245,4567375⟩,
  ⟨4331090,4567227⟩,
  ⟨4330935,4567079⟩,
  ⟨4330779,4566931⟩,
  ⟨4330624,4566783⟩,
  ⟨4330469,4566635⟩,
  ⟨4330314,4566488⟩,
  ⟨4330159,4566340⟩,
  ⟨4330004,4566192⟩,
  ⟨4329849,4566045⟩,
  ⟨4329695,4565897⟩,
  ⟨4329540,4565750⟩,
  ⟨4329385,4565602⟩,
  ⟨4329230,4565455⟩
]

theorem screenB536700Block02816_02848 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02816 screenB536700Boundary02848 screenB536700Rows02816_02848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 2816 screenB536700Rows02816_02848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows02848_02880 : List CellEndpoint := [
  ⟨4329076,4565308⟩,
  ⟨4328921,4565160⟩,
  ⟨4328767,4565013⟩,
  ⟨4328612,4564866⟩,
  ⟨4328458,4564719⟩,
  ⟨4328303,4564572⟩,
  ⟨4328149,4564425⟩,
  ⟨4327995,4564278⟩,
  ⟨4327840,4564131⟩,
  ⟨4327686,4563984⟩,
  ⟨4327532,4563837⟩,
  ⟨4327378,4563690⟩,
  ⟨4327224,4563543⟩,
  ⟨4327070,4563397⟩,
  ⟨4326916,4563250⟩,
  ⟨4326762,4563103⟩,
  ⟨4326608,4562957⟩,
  ⟨4326454,4562810⟩,
  ⟨4326301,4562664⟩,
  ⟨4326147,4562517⟩,
  ⟨4325993,4562371⟩,
  ⟨4325840,4562225⟩,
  ⟨4325686,4562078⟩,
  ⟨4325532,4561932⟩,
  ⟨4325379,4561786⟩,
  ⟨4325226,4561640⟩,
  ⟨4325072,4561494⟩,
  ⟨4324919,4561348⟩,
  ⟨4324766,4561202⟩,
  ⟨4324612,4561056⟩,
  ⟨4324459,4560910⟩,
  ⟨4324306,4560764⟩
]

theorem screenB536700Block02848_02880 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02848 screenB536700Boundary02880 screenB536700Rows02848_02880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 2848 screenB536700Rows02848_02880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows02880_02912 : List CellEndpoint := [
  ⟨4324153,4560618⟩,
  ⟨4324000,4560472⟩,
  ⟨4323847,4560326⟩,
  ⟨4323694,4560181⟩,
  ⟨4323541,4560035⟩,
  ⟨4323388,4559889⟩,
  ⟨4323235,4559744⟩,
  ⟨4323083,4559598⟩,
  ⟨4322930,4559453⟩,
  ⟨4322777,4559307⟩,
  ⟨4322625,4559162⟩,
  ⟨4322472,4559017⟩,
  ⟨4322320,4558871⟩,
  ⟨4322167,4558726⟩,
  ⟨4322015,4558581⟩,
  ⟨4321862,4558436⟩,
  ⟨4321710,4558291⟩,
  ⟨4321558,4558146⟩,
  ⟨4321406,4558001⟩,
  ⟨4321253,4557856⟩,
  ⟨4321101,4557711⟩,
  ⟨4320949,4557566⟩,
  ⟨4320797,4557421⟩,
  ⟨4320645,4557276⟩,
  ⟨4320493,4557132⟩,
  ⟨4320341,4556987⟩,
  ⟨4320190,4556842⟩,
  ⟨4320038,4556698⟩,
  ⟨4319886,4556553⟩,
  ⟨4319734,4556409⟩,
  ⟨4319583,4556264⟩,
  ⟨4319431,4556120⟩
]

theorem screenB536700Block02880_02912 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02880 screenB536700Boundary02912 screenB536700Rows02880_02912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 2880 screenB536700Rows02880_02912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows02912_02944 : List CellEndpoint := [
  ⟨4319280,4555975⟩,
  ⟨4319128,4555831⟩,
  ⟨4318977,4555687⟩,
  ⟨4318825,4555543⟩,
  ⟨4318674,4555398⟩,
  ⟨4318522,4555254⟩,
  ⟨4318371,4555110⟩,
  ⟨4318220,4554966⟩,
  ⟨4318069,4554822⟩,
  ⟨4317918,4554678⟩,
  ⟨4317767,4554534⟩,
  ⟨4317616,4554390⟩,
  ⟨4317465,4554247⟩,
  ⟨4317314,4554103⟩,
  ⟨4317163,4553959⟩,
  ⟨4317012,4553815⟩,
  ⟨4316861,4553672⟩,
  ⟨4316710,4553528⟩,
  ⟨4316560,4553385⟩,
  ⟨4316409,4553241⟩,
  ⟨4316258,4553098⟩,
  ⟨4316108,4552954⟩,
  ⟨4315957,4552811⟩,
  ⟨4315807,4552667⟩,
  ⟨4315656,4552524⟩,
  ⟨4315506,4552381⟩,
  ⟨4315355,4552238⟩,
  ⟨4315205,4552095⟩,
  ⟨4315055,4551952⟩,
  ⟨4314905,4551808⟩,
  ⟨4314755,4551665⟩,
  ⟨4314604,4551522⟩
]

theorem screenB536700Block02912_02944 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02912 screenB536700Boundary02944 screenB536700Rows02912_02944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 2912 screenB536700Rows02912_02944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows02944_02976 : List CellEndpoint := [
  ⟨4314454,4551380⟩,
  ⟨4314304,4551237⟩,
  ⟨4314154,4551094⟩,
  ⟨4314005,4550951⟩,
  ⟨4313855,4550808⟩,
  ⟨4313705,4550666⟩,
  ⟨4313555,4550523⟩,
  ⟨4313405,4550380⟩,
  ⟨4313256,4550238⟩,
  ⟨4313106,4550095⟩,
  ⟨4312956,4549953⟩,
  ⟨4312807,4549810⟩,
  ⟨4312657,4549668⟩,
  ⟨4312508,4549525⟩,
  ⟨4312358,4549383⟩,
  ⟨4312209,4549241⟩,
  ⟨4312060,4549099⟩,
  ⟨4311910,4548956⟩,
  ⟨4311761,4548814⟩,
  ⟨4311612,4548672⟩,
  ⟨4311463,4548530⟩,
  ⟨4311314,4548388⟩,
  ⟨4311165,4548246⟩,
  ⟨4311016,4548104⟩,
  ⟨4310867,4547962⟩,
  ⟨4310718,4547821⟩,
  ⟨4310569,4547679⟩,
  ⟨4310420,4547537⟩,
  ⟨4310271,4547395⟩,
  ⟨4310123,4547254⟩,
  ⟨4309974,4547112⟩,
  ⟨4309825,4546971⟩
]

theorem screenB536700Block02944_02976 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02944 screenB536700Boundary02976 screenB536700Rows02944_02976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 2944 screenB536700Rows02944_02976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows02976_03008 : List CellEndpoint := [
  ⟨4309677,4546829⟩,
  ⟨4309528,4546688⟩,
  ⟨4309380,4546546⟩,
  ⟨4309231,4546405⟩,
  ⟨4309083,4546263⟩,
  ⟨4308934,4546122⟩,
  ⟨4308786,4545981⟩,
  ⟨4308638,4545840⟩,
  ⟨4308489,4545698⟩,
  ⟨4308341,4545557⟩,
  ⟨4308193,4545416⟩,
  ⟨4308045,4545275⟩,
  ⟨4307897,4545134⟩,
  ⟨4307749,4544993⟩,
  ⟨4307601,4544852⟩,
  ⟨4307453,4544711⟩,
  ⟨4307305,4544571⟩,
  ⟨4307157,4544430⟩,
  ⟨4307009,4544289⟩,
  ⟨4306862,4544148⟩,
  ⟨4306714,4544008⟩,
  ⟨4306566,4543867⟩,
  ⟨4306419,4543726⟩,
  ⟨4306271,4543586⟩,
  ⟨4306124,4543445⟩,
  ⟨4305976,4543305⟩,
  ⟨4305829,4543165⟩,
  ⟨4305681,4543024⟩,
  ⟨4305534,4542884⟩,
  ⟨4305387,4542744⟩,
  ⟨4305239,4542603⟩,
  ⟨4305092,4542463⟩
]

theorem screenB536700Block02976_03008 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02976 screenB536700Boundary03008 screenB536700Rows02976_03008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 2976 screenB536700Rows02976_03008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows03008_03040 : List CellEndpoint := [
  ⟨4304945,4542323⟩,
  ⟨4304798,4542183⟩,
  ⟨4304651,4542043⟩,
  ⟨4304504,4541903⟩,
  ⟨4304357,4541763⟩,
  ⟨4304210,4541623⟩,
  ⟨4304063,4541483⟩,
  ⟨4303916,4541343⟩,
  ⟨4303769,4541203⟩,
  ⟨4303623,4541064⟩,
  ⟨4303476,4540924⟩,
  ⟨4303329,4540784⟩,
  ⟨4303183,4540645⟩,
  ⟨4303036,4540505⟩,
  ⟨4302889,4540365⟩,
  ⟨4302743,4540226⟩,
  ⟨4302596,4540087⟩,
  ⟨4302450,4539947⟩,
  ⟨4302304,4539808⟩,
  ⟨4302157,4539668⟩,
  ⟨4302011,4539529⟩,
  ⟨4301865,4539390⟩,
  ⟨4301719,4539251⟩,
  ⟨4301572,4539111⟩,
  ⟨4301426,4538972⟩,
  ⟨4301280,4538833⟩,
  ⟨4301134,4538694⟩,
  ⟨4300988,4538555⟩,
  ⟨4300842,4538416⟩,
  ⟨4300696,4538277⟩,
  ⟨4300551,4538138⟩,
  ⟨4300405,4538000⟩
]

theorem screenB536700Block03008_03040 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03008 screenB536700Boundary03040 screenB536700Rows03008_03040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 3008 screenB536700Rows03008_03040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows03040_03072 : List CellEndpoint := [
  ⟨4300259,4537861⟩,
  ⟨4300113,4537722⟩,
  ⟨4299968,4537583⟩,
  ⟨4299822,4537445⟩,
  ⟨4299676,4537306⟩,
  ⟨4299531,4537167⟩,
  ⟨4299385,4537029⟩,
  ⟨4299240,4536890⟩,
  ⟨4299094,4536752⟩,
  ⟨4298949,4536613⟩,
  ⟨4298804,4536475⟩,
  ⟨4298658,4536337⟩,
  ⟨4298513,4536198⟩,
  ⟨4298368,4536060⟩,
  ⟨4298223,4535922⟩,
  ⟨4298078,4535784⟩,
  ⟨4297933,4535646⟩,
  ⟨4297788,4535508⟩,
  ⟨4297643,4535370⟩,
  ⟨4297498,4535232⟩,
  ⟨4297353,4535094⟩,
  ⟨4297208,4534956⟩,
  ⟨4297063,4534818⟩,
  ⟨4296918,4534680⟩,
  ⟨4296774,4534542⟩,
  ⟨4296629,4534404⟩,
  ⟨4296484,4534267⟩,
  ⟨4296340,4534129⟩,
  ⟨4296195,4533991⟩,
  ⟨4296051,4533854⟩,
  ⟨4295906,4533716⟩,
  ⟨4295762,4533579⟩
]

theorem screenB536700Block03040_03072 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03040 screenB536700Boundary03072 screenB536700Rows03040_03072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 3040 screenB536700Rows03040_03072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows02048_02112 : List CellEndpoint := screenB536700Rows02048_02080++screenB536700Rows02080_02112
theorem screenB536700Block02048_02112 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02048 screenB536700Boundary02112 screenB536700Rows02048_02112 :=
  screenB536700Block02048_02080.append screenB536700Block02080_02112

def screenB536700Rows02112_02176 : List CellEndpoint := screenB536700Rows02112_02144++screenB536700Rows02144_02176
theorem screenB536700Block02112_02176 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02112 screenB536700Boundary02176 screenB536700Rows02112_02176 :=
  screenB536700Block02112_02144.append screenB536700Block02144_02176

def screenB536700Rows02048_02176 : List CellEndpoint := screenB536700Rows02048_02112++screenB536700Rows02112_02176
theorem screenB536700Block02048_02176 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02048 screenB536700Boundary02176 screenB536700Rows02048_02176 :=
  screenB536700Block02048_02112.append screenB536700Block02112_02176

def screenB536700Rows02176_02240 : List CellEndpoint := screenB536700Rows02176_02208++screenB536700Rows02208_02240
theorem screenB536700Block02176_02240 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02176 screenB536700Boundary02240 screenB536700Rows02176_02240 :=
  screenB536700Block02176_02208.append screenB536700Block02208_02240

def screenB536700Rows02240_02304 : List CellEndpoint := screenB536700Rows02240_02272++screenB536700Rows02272_02304
theorem screenB536700Block02240_02304 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02240 screenB536700Boundary02304 screenB536700Rows02240_02304 :=
  screenB536700Block02240_02272.append screenB536700Block02272_02304

def screenB536700Rows02176_02304 : List CellEndpoint := screenB536700Rows02176_02240++screenB536700Rows02240_02304
theorem screenB536700Block02176_02304 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02176 screenB536700Boundary02304 screenB536700Rows02176_02304 :=
  screenB536700Block02176_02240.append screenB536700Block02240_02304

def screenB536700Rows02048_02304 : List CellEndpoint := screenB536700Rows02048_02176++screenB536700Rows02176_02304
theorem screenB536700Block02048_02304 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02048 screenB536700Boundary02304 screenB536700Rows02048_02304 :=
  screenB536700Block02048_02176.append screenB536700Block02176_02304

def screenB536700Rows02304_02368 : List CellEndpoint := screenB536700Rows02304_02336++screenB536700Rows02336_02368
theorem screenB536700Block02304_02368 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02304 screenB536700Boundary02368 screenB536700Rows02304_02368 :=
  screenB536700Block02304_02336.append screenB536700Block02336_02368

def screenB536700Rows02368_02432 : List CellEndpoint := screenB536700Rows02368_02400++screenB536700Rows02400_02432
theorem screenB536700Block02368_02432 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02368 screenB536700Boundary02432 screenB536700Rows02368_02432 :=
  screenB536700Block02368_02400.append screenB536700Block02400_02432

def screenB536700Rows02304_02432 : List CellEndpoint := screenB536700Rows02304_02368++screenB536700Rows02368_02432
theorem screenB536700Block02304_02432 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02304 screenB536700Boundary02432 screenB536700Rows02304_02432 :=
  screenB536700Block02304_02368.append screenB536700Block02368_02432

def screenB536700Rows02432_02496 : List CellEndpoint := screenB536700Rows02432_02464++screenB536700Rows02464_02496
theorem screenB536700Block02432_02496 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02432 screenB536700Boundary02496 screenB536700Rows02432_02496 :=
  screenB536700Block02432_02464.append screenB536700Block02464_02496

def screenB536700Rows02496_02560 : List CellEndpoint := screenB536700Rows02496_02528++screenB536700Rows02528_02560
theorem screenB536700Block02496_02560 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02496 screenB536700Boundary02560 screenB536700Rows02496_02560 :=
  screenB536700Block02496_02528.append screenB536700Block02528_02560

def screenB536700Rows02432_02560 : List CellEndpoint := screenB536700Rows02432_02496++screenB536700Rows02496_02560
theorem screenB536700Block02432_02560 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02432 screenB536700Boundary02560 screenB536700Rows02432_02560 :=
  screenB536700Block02432_02496.append screenB536700Block02496_02560

def screenB536700Rows02304_02560 : List CellEndpoint := screenB536700Rows02304_02432++screenB536700Rows02432_02560
theorem screenB536700Block02304_02560 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02304 screenB536700Boundary02560 screenB536700Rows02304_02560 :=
  screenB536700Block02304_02432.append screenB536700Block02432_02560

def screenB536700Rows02048_02560 : List CellEndpoint := screenB536700Rows02048_02304++screenB536700Rows02304_02560
theorem screenB536700Block02048_02560 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02048 screenB536700Boundary02560 screenB536700Rows02048_02560 :=
  screenB536700Block02048_02304.append screenB536700Block02304_02560

def screenB536700Rows02560_02624 : List CellEndpoint := screenB536700Rows02560_02592++screenB536700Rows02592_02624
theorem screenB536700Block02560_02624 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02560 screenB536700Boundary02624 screenB536700Rows02560_02624 :=
  screenB536700Block02560_02592.append screenB536700Block02592_02624

def screenB536700Rows02624_02688 : List CellEndpoint := screenB536700Rows02624_02656++screenB536700Rows02656_02688
theorem screenB536700Block02624_02688 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02624 screenB536700Boundary02688 screenB536700Rows02624_02688 :=
  screenB536700Block02624_02656.append screenB536700Block02656_02688

def screenB536700Rows02560_02688 : List CellEndpoint := screenB536700Rows02560_02624++screenB536700Rows02624_02688
theorem screenB536700Block02560_02688 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02560 screenB536700Boundary02688 screenB536700Rows02560_02688 :=
  screenB536700Block02560_02624.append screenB536700Block02624_02688

def screenB536700Rows02688_02752 : List CellEndpoint := screenB536700Rows02688_02720++screenB536700Rows02720_02752
theorem screenB536700Block02688_02752 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02688 screenB536700Boundary02752 screenB536700Rows02688_02752 :=
  screenB536700Block02688_02720.append screenB536700Block02720_02752

def screenB536700Rows02752_02816 : List CellEndpoint := screenB536700Rows02752_02784++screenB536700Rows02784_02816
theorem screenB536700Block02752_02816 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02752 screenB536700Boundary02816 screenB536700Rows02752_02816 :=
  screenB536700Block02752_02784.append screenB536700Block02784_02816

def screenB536700Rows02688_02816 : List CellEndpoint := screenB536700Rows02688_02752++screenB536700Rows02752_02816
theorem screenB536700Block02688_02816 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02688 screenB536700Boundary02816 screenB536700Rows02688_02816 :=
  screenB536700Block02688_02752.append screenB536700Block02752_02816

def screenB536700Rows02560_02816 : List CellEndpoint := screenB536700Rows02560_02688++screenB536700Rows02688_02816
theorem screenB536700Block02560_02816 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02560 screenB536700Boundary02816 screenB536700Rows02560_02816 :=
  screenB536700Block02560_02688.append screenB536700Block02688_02816

def screenB536700Rows02816_02880 : List CellEndpoint := screenB536700Rows02816_02848++screenB536700Rows02848_02880
theorem screenB536700Block02816_02880 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02816 screenB536700Boundary02880 screenB536700Rows02816_02880 :=
  screenB536700Block02816_02848.append screenB536700Block02848_02880

def screenB536700Rows02880_02944 : List CellEndpoint := screenB536700Rows02880_02912++screenB536700Rows02912_02944
theorem screenB536700Block02880_02944 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02880 screenB536700Boundary02944 screenB536700Rows02880_02944 :=
  screenB536700Block02880_02912.append screenB536700Block02912_02944

def screenB536700Rows02816_02944 : List CellEndpoint := screenB536700Rows02816_02880++screenB536700Rows02880_02944
theorem screenB536700Block02816_02944 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02816 screenB536700Boundary02944 screenB536700Rows02816_02944 :=
  screenB536700Block02816_02880.append screenB536700Block02880_02944

def screenB536700Rows02944_03008 : List CellEndpoint := screenB536700Rows02944_02976++screenB536700Rows02976_03008
theorem screenB536700Block02944_03008 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02944 screenB536700Boundary03008 screenB536700Rows02944_03008 :=
  screenB536700Block02944_02976.append screenB536700Block02976_03008

def screenB536700Rows03008_03072 : List CellEndpoint := screenB536700Rows03008_03040++screenB536700Rows03040_03072
theorem screenB536700Block03008_03072 : GridCertificateBlock screenB536700Parameters screenB536700Boundary03008 screenB536700Boundary03072 screenB536700Rows03008_03072 :=
  screenB536700Block03008_03040.append screenB536700Block03040_03072

def screenB536700Rows02944_03072 : List CellEndpoint := screenB536700Rows02944_03008++screenB536700Rows03008_03072
theorem screenB536700Block02944_03072 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02944 screenB536700Boundary03072 screenB536700Rows02944_03072 :=
  screenB536700Block02944_03008.append screenB536700Block03008_03072

def screenB536700Rows02816_03072 : List CellEndpoint := screenB536700Rows02816_02944++screenB536700Rows02944_03072
theorem screenB536700Block02816_03072 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02816 screenB536700Boundary03072 screenB536700Rows02816_03072 :=
  screenB536700Block02816_02944.append screenB536700Block02944_03072

def screenB536700Rows02560_03072 : List CellEndpoint := screenB536700Rows02560_02816++screenB536700Rows02816_03072
theorem screenB536700Block02560_03072 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02560 screenB536700Boundary03072 screenB536700Rows02560_03072 :=
  screenB536700Block02560_02816.append screenB536700Block02816_03072

def screenB536700Rows02048_03072 : List CellEndpoint := screenB536700Rows02048_02560++screenB536700Rows02560_03072
theorem screenB536700Block02048_03072 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02048 screenB536700Boundary03072 screenB536700Rows02048_03072 :=
  screenB536700Block02048_02560.append screenB536700Block02560_03072

end V8.RealModel.ScreenGrid
