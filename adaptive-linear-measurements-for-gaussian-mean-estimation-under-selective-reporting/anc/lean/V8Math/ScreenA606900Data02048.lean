import V8Math.ScreenA606900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA606900Rows02048_02080 : List CellEndpoint := [
  ⟨4498569,4727042⟩,
  ⟨4498361,4726843⟩,
  ⟨4498154,4726645⟩,
  ⟨4497947,4726447⟩,
  ⟨4497739,4726249⟩,
  ⟨4497532,4726051⟩,
  ⟨4497325,4725853⟩,
  ⟨4497118,4725655⟩,
  ⟨4496912,4725458⟩,
  ⟨4496705,4725260⟩,
  ⟨4496498,4725062⟩,
  ⟨4496291,4724865⟩,
  ⟨4496085,4724668⟩,
  ⟨4495879,4724470⟩,
  ⟨4495672,4724273⟩,
  ⟨4495466,4724076⟩,
  ⟨4495260,4723879⟩,
  ⟨4495054,4723682⟩,
  ⟨4494848,4723485⟩,
  ⟨4494642,4723289⟩,
  ⟨4494436,4723092⟩,
  ⟨4494231,4722895⟩,
  ⟨4494025,4722699⟩,
  ⟨4493820,4722503⟩,
  ⟨4493614,4722306⟩,
  ⟨4493409,4722110⟩,
  ⟨4493204,4721914⟩,
  ⟨4492999,4721718⟩,
  ⟨4492794,4721522⟩,
  ⟨4492589,4721326⟩,
  ⟨4492384,4721130⟩,
  ⟨4492179,4720935⟩
]

theorem screenA606900Block02048_02080 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02048 screenA606900Boundary02080 screenA606900Rows02048_02080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 2048 screenA606900Rows02048_02080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows02080_02112 : List CellEndpoint := [
  ⟨4491974,4720739⟩,
  ⟨4491770,4720543⟩,
  ⟨4491565,4720348⟩,
  ⟨4491361,4720153⟩,
  ⟨4491156,4719957⟩,
  ⟨4490952,4719762⟩,
  ⟨4490748,4719567⟩,
  ⟨4490544,4719372⟩,
  ⟨4490340,4719177⟩,
  ⟨4490136,4718982⟩,
  ⟨4489932,4718788⟩,
  ⟨4489729,4718593⟩,
  ⟨4489525,4718398⟩,
  ⟨4489322,4718204⟩,
  ⟨4489118,4718010⟩,
  ⟨4488915,4717815⟩,
  ⟨4488712,4717621⟩,
  ⟨4488508,4717427⟩,
  ⟨4488305,4717233⟩,
  ⟨4488102,4717039⟩,
  ⟨4487899,4716845⟩,
  ⟨4487697,4716651⟩,
  ⟨4487494,4716457⟩,
  ⟨4487291,4716264⟩,
  ⟨4487089,4716070⟩,
  ⟨4486886,4715877⟩,
  ⟨4486684,4715683⟩,
  ⟨4486482,4715490⟩,
  ⟨4486279,4715297⟩,
  ⟨4486077,4715104⟩,
  ⟨4485875,4714911⟩,
  ⟨4485673,4714718⟩
]

theorem screenA606900Block02080_02112 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02080 screenA606900Boundary02112 screenA606900Rows02080_02112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 2080 screenA606900Rows02080_02112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows02112_02144 : List CellEndpoint := [
  ⟨4485472,4714525⟩,
  ⟨4485270,4714332⟩,
  ⟨4485068,4714139⟩,
  ⟨4484867,4713947⟩,
  ⟨4484665,4713754⟩,
  ⟨4484464,4713562⟩,
  ⟨4484262,4713369⟩,
  ⟨4484061,4713177⟩,
  ⟨4483860,4712985⟩,
  ⟨4483659,4712793⟩,
  ⟨4483458,4712601⟩,
  ⟨4483257,4712409⟩,
  ⟨4483056,4712217⟩,
  ⟨4482855,4712025⟩,
  ⟨4482655,4711833⟩,
  ⟨4482454,4711642⟩,
  ⟨4482254,4711450⟩,
  ⟨4482053,4711259⟩,
  ⟨4481853,4711067⟩,
  ⟨4481653,4710876⟩,
  ⟨4481453,4710685⟩,
  ⟨4481253,4710494⟩,
  ⟨4481053,4710303⟩,
  ⟨4480853,4710112⟩,
  ⟨4480653,4709921⟩,
  ⟨4480454,4709730⟩,
  ⟨4480254,4709539⟩,
  ⟨4480054,4709349⟩,
  ⟨4479855,4709158⟩,
  ⟨4479656,4708968⟩,
  ⟨4479456,4708777⟩,
  ⟨4479257,4708587⟩
]

theorem screenA606900Block02112_02144 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02112 screenA606900Boundary02144 screenA606900Rows02112_02144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 2112 screenA606900Rows02112_02144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows02144_02176 : List CellEndpoint := [
  ⟨4479058,4708397⟩,
  ⟨4478859,4708207⟩,
  ⟨4478660,4708017⟩,
  ⟨4478461,4707827⟩,
  ⟨4478263,4707637⟩,
  ⟨4478064,4707447⟩,
  ⟨4477865,4707257⟩,
  ⟨4477667,4707068⟩,
  ⟨4477468,4706878⟩,
  ⟨4477270,4706688⟩,
  ⟨4477072,4706499⟩,
  ⟨4476874,4706310⟩,
  ⟨4476676,4706120⟩,
  ⟨4476478,4705931⟩,
  ⟨4476280,4705742⟩,
  ⟨4476082,4705553⟩,
  ⟨4475884,4705364⟩,
  ⟨4475686,4705175⟩,
  ⟨4475489,4704987⟩,
  ⟨4475291,4704798⟩,
  ⟨4475094,4704609⟩,
  ⟨4474897,4704421⟩,
  ⟨4474699,4704232⟩,
  ⟨4474502,4704044⟩,
  ⟨4474305,4703856⟩,
  ⟨4474108,4703668⟩,
  ⟨4473911,4703479⟩,
  ⟨4473714,4703291⟩,
  ⟨4473518,4703103⟩,
  ⟨4473321,4702916⟩,
  ⟨4473124,4702728⟩,
  ⟨4472928,4702540⟩
]

theorem screenA606900Block02144_02176 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02144 screenA606900Boundary02176 screenA606900Rows02144_02176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 2144 screenA606900Rows02144_02176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows02176_02208 : List CellEndpoint := [
  ⟨4472731,4702352⟩,
  ⟨4472535,4702165⟩,
  ⟨4472339,4701977⟩,
  ⟨4472143,4701790⟩,
  ⟨4471947,4701603⟩,
  ⟨4471751,4701415⟩,
  ⟨4471555,4701228⟩,
  ⟨4471359,4701041⟩,
  ⟨4471163,4700854⟩,
  ⟨4470967,4700667⟩,
  ⟨4470772,4700480⟩,
  ⟨4470576,4700293⟩,
  ⟨4470381,4700107⟩,
  ⟨4470185,4699920⟩,
  ⟨4469990,4699734⟩,
  ⟨4469795,4699547⟩,
  ⟨4469600,4699361⟩,
  ⟨4469405,4699174⟩,
  ⟨4469210,4698988⟩,
  ⟨4469015,4698802⟩,
  ⟨4468820,4698616⟩,
  ⟨4468625,4698430⟩,
  ⟨4468431,4698244⟩,
  ⟨4468236,4698058⟩,
  ⟨4468042,4697872⟩,
  ⟨4467847,4697687⟩,
  ⟨4467653,4697501⟩,
  ⟨4467459,4697316⟩,
  ⟨4467265,4697130⟩,
  ⟨4467071,4696945⟩,
  ⟨4466877,4696759⟩,
  ⟨4466683,4696574⟩
]

theorem screenA606900Block02176_02208 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02176 screenA606900Boundary02208 screenA606900Rows02176_02208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 2176 screenA606900Rows02176_02208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows02208_02240 : List CellEndpoint := [
  ⟨4466489,4696389⟩,
  ⟨4466295,4696204⟩,
  ⟨4466102,4696019⟩,
  ⟨4465908,4695834⟩,
  ⟨4465714,4695649⟩,
  ⟨4465521,4695464⟩,
  ⟨4465328,4695280⟩,
  ⟨4465134,4695095⟩,
  ⟨4464941,4694911⟩,
  ⟨4464748,4694726⟩,
  ⟨4464555,4694542⟩,
  ⟨4464362,4694357⟩,
  ⟨4464169,4694173⟩,
  ⟨4463976,4693989⟩,
  ⟨4463784,4693805⟩,
  ⟨4463591,4693621⟩,
  ⟨4463399,4693437⟩,
  ⟨4463206,4693253⟩,
  ⟨4463014,4693070⟩,
  ⟨4462821,4692886⟩,
  ⟨4462629,4692702⟩,
  ⟨4462437,4692519⟩,
  ⟨4462245,4692335⟩,
  ⟨4462053,4692152⟩,
  ⟨4461861,4691968⟩,
  ⟨4461669,4691785⟩,
  ⟨4461477,4691602⟩,
  ⟨4461286,4691419⟩,
  ⟨4461094,4691236⟩,
  ⟨4460903,4691053⟩,
  ⟨4460711,4690870⟩,
  ⟨4460520,4690687⟩
]

theorem screenA606900Block02208_02240 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02208 screenA606900Boundary02240 screenA606900Rows02208_02240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 2208 screenA606900Rows02208_02240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows02240_02272 : List CellEndpoint := [
  ⟨4460328,4690505⟩,
  ⟨4460137,4690322⟩,
  ⟨4459946,4690139⟩,
  ⟨4459755,4689957⟩,
  ⟨4459564,4689775⟩,
  ⟨4459373,4689592⟩,
  ⟨4459182,4689410⟩,
  ⟨4458991,4689228⟩,
  ⟨4458801,4689046⟩,
  ⟨4458610,4688864⟩,
  ⟨4458420,4688682⟩,
  ⟨4458229,4688500⟩,
  ⟨4458039,4688318⟩,
  ⟨4457849,4688136⟩,
  ⟨4457658,4687955⟩,
  ⟨4457468,4687773⟩,
  ⟨4457278,4687591⟩,
  ⟨4457088,4687410⟩,
  ⟨4456898,4687229⟩,
  ⟨4456708,4687047⟩,
  ⟨4456519,4686866⟩,
  ⟨4456329,4686685⟩,
  ⟨4456139,4686504⟩,
  ⟨4455950,4686323⟩,
  ⟨4455760,4686142⟩,
  ⟨4455571,4685961⟩,
  ⟨4455382,4685780⟩,
  ⟨4455192,4685600⟩,
  ⟨4455003,4685419⟩,
  ⟨4454814,4685238⟩,
  ⟨4454625,4685058⟩,
  ⟨4454436,4684877⟩
]

theorem screenA606900Block02240_02272 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02240 screenA606900Boundary02272 screenA606900Rows02240_02272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 2240 screenA606900Rows02240_02272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows02272_02304 : List CellEndpoint := [
  ⟨4454248,4684697⟩,
  ⟨4454059,4684517⟩,
  ⟨4453870,4684337⟩,
  ⟨4453681,4684157⟩,
  ⟨4453493,4683976⟩,
  ⟨4453304,4683796⟩,
  ⟨4453116,4683617⟩,
  ⟨4452928,4683437⟩,
  ⟨4452740,4683257⟩,
  ⟨4452551,4683077⟩,
  ⟨4452363,4682898⟩,
  ⟨4452175,4682718⟩,
  ⟨4451987,4682539⟩,
  ⟨4451799,4682359⟩,
  ⟨4451612,4682180⟩,
  ⟨4451424,4682001⟩,
  ⟨4451236,4681821⟩,
  ⟨4451049,4681642⟩,
  ⟨4450861,4681463⟩,
  ⟨4450674,4681284⟩,
  ⟨4450487,4681105⟩,
  ⟨4450299,4680927⟩,
  ⟨4450112,4680748⟩,
  ⟨4449925,4680569⟩,
  ⟨4449738,4680391⟩,
  ⟨4449551,4680212⟩,
  ⟨4449364,4680034⟩,
  ⟨4449177,4679855⟩,
  ⟨4448990,4679677⟩,
  ⟨4448804,4679499⟩,
  ⟨4448617,4679320⟩,
  ⟨4448431,4679142⟩
]

theorem screenA606900Block02272_02304 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02272 screenA606900Boundary02304 screenA606900Rows02272_02304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 2272 screenA606900Rows02272_02304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows02304_02336 : List CellEndpoint := [
  ⟨4448244,4678964⟩,
  ⟨4448058,4678786⟩,
  ⟨4447872,4678608⟩,
  ⟨4447685,4678431⟩,
  ⟨4447499,4678253⟩,
  ⟨4447313,4678075⟩,
  ⟨4447127,4677897⟩,
  ⟨4446941,4677720⟩,
  ⟨4446755,4677542⟩,
  ⟨4446569,4677365⟩,
  ⟨4446384,4677188⟩,
  ⟨4446198,4677010⟩,
  ⟨4446013,4676833⟩,
  ⟨4445827,4676656⟩,
  ⟨4445642,4676479⟩,
  ⟨4445456,4676302⟩,
  ⟨4445271,4676125⟩,
  ⟨4445086,4675948⟩,
  ⟨4444901,4675772⟩,
  ⟨4444716,4675595⟩,
  ⟨4444531,4675418⟩,
  ⟨4444346,4675242⟩,
  ⟨4444161,4675065⟩,
  ⟨4443976,4674889⟩,
  ⟨4443791,4674712⟩,
  ⟨4443607,4674536⟩,
  ⟨4443422,4674360⟩,
  ⟨4443238,4674184⟩,
  ⟨4443053,4674008⟩,
  ⟨4442869,4673832⟩,
  ⟨4442685,4673656⟩,
  ⟨4442501,4673480⟩
]

theorem screenA606900Block02304_02336 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02304 screenA606900Boundary02336 screenA606900Rows02304_02336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 2304 screenA606900Rows02304_02336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows02336_02368 : List CellEndpoint := [
  ⟨4442316,4673304⟩,
  ⟨4442132,4673128⟩,
  ⟨4441948,4672953⟩,
  ⟨4441764,4672777⟩,
  ⟨4441581,4672602⟩,
  ⟨4441397,4672426⟩,
  ⟨4441213,4672251⟩,
  ⟨4441030,4672075⟩,
  ⟨4440846,4671900⟩,
  ⟨4440663,4671725⟩,
  ⟨4440479,4671550⟩,
  ⟨4440296,4671375⟩,
  ⟨4440113,4671200⟩,
  ⟨4439929,4671025⟩,
  ⟨4439746,4670850⟩,
  ⟨4439563,4670675⟩,
  ⟨4439380,4670501⟩,
  ⟨4439197,4670326⟩,
  ⟨4439014,4670151⟩,
  ⟨4438832,4669977⟩,
  ⟨4438649,4669803⟩,
  ⟨4438466,4669628⟩,
  ⟨4438284,4669454⟩,
  ⟨4438101,4669280⟩,
  ⟨4437919,4669106⟩,
  ⟨4437737,4668931⟩,
  ⟨4437554,4668757⟩,
  ⟨4437372,4668583⟩,
  ⟨4437190,4668410⟩,
  ⟨4437008,4668236⟩,
  ⟨4436826,4668062⟩,
  ⟨4436644,4667888⟩
]

theorem screenA606900Block02336_02368 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02336 screenA606900Boundary02368 screenA606900Rows02336_02368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 2336 screenA606900Rows02336_02368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows02368_02400 : List CellEndpoint := [
  ⟨4436462,4667715⟩,
  ⟨4436280,4667541⟩,
  ⟨4436099,4667368⟩,
  ⟨4435917,4667194⟩,
  ⟨4435735,4667021⟩,
  ⟨4435554,4666848⟩,
  ⟨4435372,4666674⟩,
  ⟨4435191,4666501⟩,
  ⟨4435010,4666328⟩,
  ⟨4434829,4666155⟩,
  ⟨4434647,4665982⟩,
  ⟨4434466,4665809⟩,
  ⟨4434285,4665637⟩,
  ⟨4434104,4665464⟩,
  ⟨4433923,4665291⟩,
  ⟨4433743,4665119⟩,
  ⟨4433562,4664946⟩,
  ⟨4433381,4664774⟩,
  ⟨4433201,4664601⟩,
  ⟨4433020,4664429⟩,
  ⟨4432840,4664256⟩,
  ⟨4432659,4664084⟩,
  ⟨4432479,4663912⟩,
  ⟨4432299,4663740⟩,
  ⟨4432118,4663568⟩,
  ⟨4431938,4663396⟩,
  ⟨4431758,4663224⟩,
  ⟨4431578,4663052⟩,
  ⟨4431398,4662881⟩,
  ⟨4431218,4662709⟩,
  ⟨4431039,4662537⟩,
  ⟨4430859,4662366⟩
]

theorem screenA606900Block02368_02400 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02368 screenA606900Boundary02400 screenA606900Rows02368_02400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 2368 screenA606900Rows02368_02400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows02400_02432 : List CellEndpoint := [
  ⟨4430679,4662194⟩,
  ⟨4430500,4662023⟩,
  ⟨4430320,4661852⟩,
  ⟨4430141,4661680⟩,
  ⟨4429961,4661509⟩,
  ⟨4429782,4661338⟩,
  ⟨4429603,4661167⟩,
  ⟨4429424,4660996⟩,
  ⟨4429245,4660825⟩,
  ⟨4429066,4660654⟩,
  ⟨4428887,4660483⟩,
  ⟨4428708,4660312⟩,
  ⟨4428529,4660142⟩,
  ⟨4428350,4659971⟩,
  ⟨4428171,4659800⟩,
  ⟨4427993,4659630⟩,
  ⟨4427814,4659459⟩,
  ⟨4427636,4659289⟩,
  ⟨4427457,4659119⟩,
  ⟨4427279,4658948⟩,
  ⟨4427101,4658778⟩,
  ⟨4426922,4658608⟩,
  ⟨4426744,4658438⟩,
  ⟨4426566,4658268⟩,
  ⟨4426388,4658098⟩,
  ⟨4426210,4657928⟩,
  ⟨4426032,4657759⟩,
  ⟨4425854,4657589⟩,
  ⟨4425677,4657419⟩,
  ⟨4425499,4657250⟩,
  ⟨4425321,4657080⟩,
  ⟨4425144,4656910⟩
]

theorem screenA606900Block02400_02432 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02400 screenA606900Boundary02432 screenA606900Rows02400_02432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 2400 screenA606900Rows02400_02432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows02432_02464 : List CellEndpoint := [
  ⟨4424966,4656741⟩,
  ⟨4424789,4656572⟩,
  ⟨4424612,4656402⟩,
  ⟨4424434,4656233⟩,
  ⟨4424257,4656064⟩,
  ⟨4424080,4655895⟩,
  ⟨4423903,4655726⟩,
  ⟨4423726,4655557⟩,
  ⟨4423549,4655388⟩,
  ⟨4423372,4655219⟩,
  ⟨4423195,4655050⟩,
  ⟨4423018,4654882⟩,
  ⟨4422842,4654713⟩,
  ⟨4422665,4654545⟩,
  ⟨4422488,4654376⟩,
  ⟨4422312,4654208⟩,
  ⟨4422135,4654039⟩,
  ⟨4421959,4653871⟩,
  ⟨4421783,4653703⟩,
  ⟨4421607,4653534⟩,
  ⟨4421430,4653366⟩,
  ⟨4421254,4653198⟩,
  ⟨4421078,4653030⟩,
  ⟨4420902,4652862⟩,
  ⟨4420726,4652694⟩,
  ⟨4420551,4652526⟩,
  ⟨4420375,4652359⟩,
  ⟨4420199,4652191⟩,
  ⟨4420023,4652023⟩,
  ⟨4419848,4651856⟩,
  ⟨4419672,4651688⟩,
  ⟨4419497,4651521⟩
]

theorem screenA606900Block02432_02464 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02432 screenA606900Boundary02464 screenA606900Rows02432_02464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 2432 screenA606900Rows02432_02464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows02464_02496 : List CellEndpoint := [
  ⟨4419321,4651353⟩,
  ⟨4419146,4651186⟩,
  ⟨4418971,4651019⟩,
  ⟨4418796,4650852⟩,
  ⟨4418620,4650684⟩,
  ⟨4418445,4650517⟩,
  ⟨4418270,4650350⟩,
  ⟨4418095,4650183⟩,
  ⟨4417921,4650016⟩,
  ⟨4417746,4649850⟩,
  ⟨4417571,4649683⟩,
  ⟨4417396,4649516⟩,
  ⟨4417222,4649350⟩,
  ⟨4417047,4649183⟩,
  ⟨4416873,4649016⟩,
  ⟨4416698,4648850⟩,
  ⟨4416524,4648684⟩,
  ⟨4416350,4648517⟩,
  ⟨4416175,4648351⟩,
  ⟨4416001,4648185⟩,
  ⟨4415827,4648019⟩,
  ⟨4415653,4647852⟩,
  ⟨4415479,4647686⟩,
  ⟨4415305,4647520⟩,
  ⟨4415131,4647355⟩,
  ⟨4414958,4647189⟩,
  ⟨4414784,4647023⟩,
  ⟨4414610,4646857⟩,
  ⟨4414437,4646692⟩,
  ⟨4414263,4646526⟩,
  ⟨4414090,4646360⟩,
  ⟨4413916,4646195⟩
]

theorem screenA606900Block02464_02496 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02464 screenA606900Boundary02496 screenA606900Rows02464_02496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 2464 screenA606900Rows02464_02496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows02496_02528 : List CellEndpoint := [
  ⟨4413743,4646029⟩,
  ⟨4413569,4645864⟩,
  ⟨4413396,4645699⟩,
  ⟨4413223,4645534⟩,
  ⟨4413050,4645368⟩,
  ⟨4412877,4645203⟩,
  ⟨4412704,4645038⟩,
  ⟨4412531,4644873⟩,
  ⟨4412358,4644708⟩,
  ⟨4412186,4644543⟩,
  ⟨4412013,4644379⟩,
  ⟨4411840,4644214⟩,
  ⟨4411668,4644049⟩,
  ⟨4411495,4643885⟩,
  ⟨4411323,4643720⟩,
  ⟨4411150,4643555⟩,
  ⟨4410978,4643391⟩,
  ⟨4410806,4643227⟩,
  ⟨4410633,4643062⟩,
  ⟨4410461,4642898⟩,
  ⟨4410289,4642734⟩,
  ⟨4410117,4642570⟩,
  ⟨4409945,4642406⟩,
  ⟨4409773,4642242⟩,
  ⟨4409601,4642078⟩,
  ⟨4409430,4641914⟩,
  ⟨4409258,4641750⟩,
  ⟨4409086,4641586⟩,
  ⟨4408915,4641422⟩,
  ⟨4408743,4641259⟩,
  ⟨4408572,4641095⟩,
  ⟨4408400,4640931⟩
]

theorem screenA606900Block02496_02528 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02496 screenA606900Boundary02528 screenA606900Rows02496_02528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 2496 screenA606900Rows02496_02528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows02528_02560 : List CellEndpoint := [
  ⟨4408229,4640768⟩,
  ⟨4408058,4640604⟩,
  ⟨4407886,4640441⟩,
  ⟨4407715,4640278⟩,
  ⟨4407544,4640115⟩,
  ⟨4407373,4639951⟩,
  ⟨4407202,4639788⟩,
  ⟨4407031,4639625⟩,
  ⟨4406860,4639462⟩,
  ⟨4406689,4639299⟩,
  ⟨4406519,4639136⟩,
  ⟨4406348,4638973⟩,
  ⟨4406177,4638811⟩,
  ⟨4406007,4638648⟩,
  ⟨4405836,4638485⟩,
  ⟨4405666,4638323⟩,
  ⟨4405496,4638160⟩,
  ⟨4405325,4637998⟩,
  ⟨4405155,4637835⟩,
  ⟨4404985,4637673⟩,
  ⟨4404815,4637510⟩,
  ⟨4404645,4637348⟩,
  ⟨4404475,4637186⟩,
  ⟨4404305,4637024⟩,
  ⟨4404135,4636862⟩,
  ⟨4403965,4636700⟩,
  ⟨4403795,4636538⟩,
  ⟨4403626,4636376⟩,
  ⟨4403456,4636214⟩,
  ⟨4403286,4636052⟩,
  ⟨4403117,4635890⟩,
  ⟨4402947,4635729⟩
]

theorem screenA606900Block02528_02560 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02528 screenA606900Boundary02560 screenA606900Rows02528_02560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 2528 screenA606900Rows02528_02560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows02048_02112 : List CellEndpoint := screenA606900Rows02048_02080++screenA606900Rows02080_02112
theorem screenA606900Block02048_02112 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02048 screenA606900Boundary02112 screenA606900Rows02048_02112 :=
  screenA606900Block02048_02080.append screenA606900Block02080_02112

def screenA606900Rows02112_02176 : List CellEndpoint := screenA606900Rows02112_02144++screenA606900Rows02144_02176
theorem screenA606900Block02112_02176 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02112 screenA606900Boundary02176 screenA606900Rows02112_02176 :=
  screenA606900Block02112_02144.append screenA606900Block02144_02176

def screenA606900Rows02048_02176 : List CellEndpoint := screenA606900Rows02048_02112++screenA606900Rows02112_02176
theorem screenA606900Block02048_02176 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02048 screenA606900Boundary02176 screenA606900Rows02048_02176 :=
  screenA606900Block02048_02112.append screenA606900Block02112_02176

def screenA606900Rows02176_02240 : List CellEndpoint := screenA606900Rows02176_02208++screenA606900Rows02208_02240
theorem screenA606900Block02176_02240 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02176 screenA606900Boundary02240 screenA606900Rows02176_02240 :=
  screenA606900Block02176_02208.append screenA606900Block02208_02240

def screenA606900Rows02240_02304 : List CellEndpoint := screenA606900Rows02240_02272++screenA606900Rows02272_02304
theorem screenA606900Block02240_02304 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02240 screenA606900Boundary02304 screenA606900Rows02240_02304 :=
  screenA606900Block02240_02272.append screenA606900Block02272_02304

def screenA606900Rows02176_02304 : List CellEndpoint := screenA606900Rows02176_02240++screenA606900Rows02240_02304
theorem screenA606900Block02176_02304 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02176 screenA606900Boundary02304 screenA606900Rows02176_02304 :=
  screenA606900Block02176_02240.append screenA606900Block02240_02304

def screenA606900Rows02048_02304 : List CellEndpoint := screenA606900Rows02048_02176++screenA606900Rows02176_02304
theorem screenA606900Block02048_02304 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02048 screenA606900Boundary02304 screenA606900Rows02048_02304 :=
  screenA606900Block02048_02176.append screenA606900Block02176_02304

def screenA606900Rows02304_02368 : List CellEndpoint := screenA606900Rows02304_02336++screenA606900Rows02336_02368
theorem screenA606900Block02304_02368 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02304 screenA606900Boundary02368 screenA606900Rows02304_02368 :=
  screenA606900Block02304_02336.append screenA606900Block02336_02368

def screenA606900Rows02368_02432 : List CellEndpoint := screenA606900Rows02368_02400++screenA606900Rows02400_02432
theorem screenA606900Block02368_02432 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02368 screenA606900Boundary02432 screenA606900Rows02368_02432 :=
  screenA606900Block02368_02400.append screenA606900Block02400_02432

def screenA606900Rows02304_02432 : List CellEndpoint := screenA606900Rows02304_02368++screenA606900Rows02368_02432
theorem screenA606900Block02304_02432 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02304 screenA606900Boundary02432 screenA606900Rows02304_02432 :=
  screenA606900Block02304_02368.append screenA606900Block02368_02432

def screenA606900Rows02432_02496 : List CellEndpoint := screenA606900Rows02432_02464++screenA606900Rows02464_02496
theorem screenA606900Block02432_02496 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02432 screenA606900Boundary02496 screenA606900Rows02432_02496 :=
  screenA606900Block02432_02464.append screenA606900Block02464_02496

def screenA606900Rows02496_02560 : List CellEndpoint := screenA606900Rows02496_02528++screenA606900Rows02528_02560
theorem screenA606900Block02496_02560 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02496 screenA606900Boundary02560 screenA606900Rows02496_02560 :=
  screenA606900Block02496_02528.append screenA606900Block02528_02560

def screenA606900Rows02432_02560 : List CellEndpoint := screenA606900Rows02432_02496++screenA606900Rows02496_02560
theorem screenA606900Block02432_02560 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02432 screenA606900Boundary02560 screenA606900Rows02432_02560 :=
  screenA606900Block02432_02496.append screenA606900Block02496_02560

def screenA606900Rows02304_02560 : List CellEndpoint := screenA606900Rows02304_02432++screenA606900Rows02432_02560
theorem screenA606900Block02304_02560 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02304 screenA606900Boundary02560 screenA606900Rows02304_02560 :=
  screenA606900Block02304_02432.append screenA606900Block02432_02560

def screenA606900Rows02048_02560 : List CellEndpoint := screenA606900Rows02048_02304++screenA606900Rows02304_02560
theorem screenA606900Block02048_02560 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02048 screenA606900Boundary02560 screenA606900Rows02048_02560 :=
  screenA606900Block02048_02304.append screenA606900Block02304_02560

end V8.RealModel.ScreenGrid
