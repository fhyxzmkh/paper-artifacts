import V8Math.ScreenB599700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB599700Rows02048_02080 : List CellEndpoint := [
  ⟨4495986,4724574⟩,
  ⟨4495778,4724375⟩,
  ⟨4495571,4724177⟩,
  ⟨4495363,4723979⟩,
  ⟨4495156,4723781⟩,
  ⟨4494949,4723583⟩,
  ⟨4494741,4723385⟩,
  ⟨4494534,4723187⟩,
  ⟨4494327,4722989⟩,
  ⟨4494120,4722791⟩,
  ⟨4493914,4722594⟩,
  ⟨4493707,4722396⟩,
  ⟨4493500,4722199⟩,
  ⟨4493294,4722001⟩,
  ⟨4493087,4721804⟩,
  ⟨4492881,4721607⟩,
  ⟨4492675,4721410⟩,
  ⟨4492469,4721213⟩,
  ⟨4492263,4721016⟩,
  ⟨4492057,4720819⟩,
  ⟨4491851,4720622⟩,
  ⟨4491645,4720426⟩,
  ⟨4491439,4720229⟩,
  ⟨4491234,4720033⟩,
  ⟨4491028,4719836⟩,
  ⟨4490823,4719640⟩,
  ⟨4490618,4719444⟩,
  ⟨4490412,4719247⟩,
  ⟨4490207,4719051⟩,
  ⟨4490002,4718855⟩,
  ⟨4489797,4718660⟩,
  ⟨4489592,4718464⟩
]

theorem screenB599700Block02048_02080 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02048 screenB599700Boundary02080 screenB599700Rows02048_02080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 2048 screenB599700Rows02048_02080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows02080_02112 : List CellEndpoint := [
  ⟨4489388,4718268⟩,
  ⟨4489183,4718073⟩,
  ⟨4488978,4717877⟩,
  ⟨4488774,4717682⟩,
  ⟨4488569,4717486⟩,
  ⟨4488365,4717291⟩,
  ⟨4488161,4717096⟩,
  ⟨4487957,4716901⟩,
  ⟨4487752,4716706⟩,
  ⟨4487548,4716511⟩,
  ⟨4487345,4716316⟩,
  ⟨4487141,4716121⟩,
  ⟨4486937,4715926⟩,
  ⟨4486733,4715732⟩,
  ⟨4486530,4715537⟩,
  ⟨4486326,4715343⟩,
  ⟨4486123,4715149⟩,
  ⟨4485920,4714954⟩,
  ⟨4485717,4714760⟩,
  ⟨4485514,4714566⟩,
  ⟨4485311,4714372⟩,
  ⟨4485108,4714178⟩,
  ⟨4484905,4713984⟩,
  ⟨4484702,4713791⟩,
  ⟨4484499,4713597⟩,
  ⟨4484297,4713404⟩,
  ⟨4484094,4713210⟩,
  ⟨4483892,4713017⟩,
  ⟨4483690,4712823⟩,
  ⟨4483487,4712630⟩,
  ⟨4483285,4712437⟩,
  ⟨4483083,4712244⟩
]

theorem screenB599700Block02080_02112 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02080 screenB599700Boundary02112 screenB599700Rows02080_02112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 2080 screenB599700Rows02080_02112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows02112_02144 : List CellEndpoint := [
  ⟨4482881,4712051⟩,
  ⟨4482679,4711858⟩,
  ⟨4482478,4711665⟩,
  ⟨4482276,4711473⟩,
  ⟨4482074,4711280⟩,
  ⟨4481873,4711087⟩,
  ⟨4481671,4710895⟩,
  ⟨4481470,4710703⟩,
  ⟨4481269,4710510⟩,
  ⟨4481068,4710318⟩,
  ⟨4480867,4710126⟩,
  ⟨4480666,4709934⟩,
  ⟨4480465,4709742⟩,
  ⟨4480264,4709550⟩,
  ⟨4480063,4709358⟩,
  ⟨4479862,4709167⟩,
  ⟨4479662,4708975⟩,
  ⟨4479461,4708783⟩,
  ⟨4479261,4708592⟩,
  ⟨4479061,4708400⟩,
  ⟨4478861,4708209⟩,
  ⟨4478660,4708018⟩,
  ⟨4478460,4707827⟩,
  ⟨4478260,4707636⟩,
  ⟨4478060,4707445⟩,
  ⟨4477861,4707254⟩,
  ⟨4477661,4707063⟩,
  ⟨4477461,4706872⟩,
  ⟨4477262,4706682⟩,
  ⟨4477062,4706491⟩,
  ⟨4476863,4706301⟩,
  ⟨4476664,4706110⟩
]

theorem screenB599700Block02112_02144 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02112 screenB599700Boundary02144 screenB599700Rows02112_02144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 2112 screenB599700Rows02112_02144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows02144_02176 : List CellEndpoint := [
  ⟨4476464,4705920⟩,
  ⟨4476265,4705730⟩,
  ⟨4476066,4705540⟩,
  ⟨4475867,4705349⟩,
  ⟨4475669,4705160⟩,
  ⟨4475470,4704970⟩,
  ⟨4475271,4704780⟩,
  ⟨4475072,4704590⟩,
  ⟨4474874,4704400⟩,
  ⟨4474675,4704211⟩,
  ⟨4474477,4704021⟩,
  ⟨4474279,4703832⟩,
  ⟨4474081,4703642⟩,
  ⟨4473883,4703453⟩,
  ⟨4473685,4703264⟩,
  ⟨4473487,4703075⟩,
  ⟨4473289,4702886⟩,
  ⟨4473091,4702697⟩,
  ⟨4472893,4702508⟩,
  ⟨4472696,4702319⟩,
  ⟨4472498,4702131⟩,
  ⟨4472301,4701942⟩,
  ⟨4472103,4701754⟩,
  ⟨4471906,4701565⟩,
  ⟨4471709,4701377⟩,
  ⟨4471512,4701188⟩,
  ⟨4471315,4701000⟩,
  ⟨4471118,4700812⟩,
  ⟨4470921,4700624⟩,
  ⟨4470724,4700436⟩,
  ⟨4470528,4700248⟩,
  ⟨4470331,4700060⟩
]

theorem screenB599700Block02144_02176 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02144 screenB599700Boundary02176 screenB599700Rows02144_02176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 2144 screenB599700Rows02144_02176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows02176_02208 : List CellEndpoint := [
  ⟨4470134,4699873⟩,
  ⟨4469938,4699685⟩,
  ⟨4469742,4699497⟩,
  ⟨4469545,4699310⟩,
  ⟨4469349,4699122⟩,
  ⟨4469153,4698935⟩,
  ⟨4468957,4698748⟩,
  ⟨4468761,4698561⟩,
  ⟨4468565,4698373⟩,
  ⟨4468369,4698186⟩,
  ⟨4468174,4697999⟩,
  ⟨4467978,4697813⟩,
  ⟨4467782,4697626⟩,
  ⟨4467587,4697439⟩,
  ⟨4467392,4697252⟩,
  ⟨4467196,4697066⟩,
  ⟨4467001,4696879⟩,
  ⟨4466806,4696693⟩,
  ⟨4466611,4696507⟩,
  ⟨4466416,4696320⟩,
  ⟨4466221,4696134⟩,
  ⟨4466026,4695948⟩,
  ⟨4465831,4695762⟩,
  ⟨4465637,4695576⟩,
  ⟨4465442,4695390⟩,
  ⟨4465248,4695205⟩,
  ⟨4465053,4695019⟩,
  ⟨4464859,4694833⟩,
  ⟨4464665,4694648⟩,
  ⟨4464471,4694462⟩,
  ⟨4464277,4694277⟩,
  ⟨4464082,4694092⟩
]

theorem screenB599700Block02176_02208 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02176 screenB599700Boundary02208 screenB599700Rows02176_02208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 2176 screenB599700Rows02176_02208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows02208_02240 : List CellEndpoint := [
  ⟨4463889,4693906⟩,
  ⟨4463695,4693721⟩,
  ⟨4463501,4693536⟩,
  ⟨4463307,4693351⟩,
  ⟨4463114,4693166⟩,
  ⟨4462920,4692981⟩,
  ⟨4462727,4692796⟩,
  ⟨4462533,4692612⟩,
  ⟨4462340,4692427⟩,
  ⟨4462147,4692243⟩,
  ⟨4461954,4692058⟩,
  ⟨4461761,4691874⟩,
  ⟨4461568,4691689⟩,
  ⟨4461375,4691505⟩,
  ⟨4461182,4691321⟩,
  ⟨4460989,4691137⟩,
  ⟨4460797,4690953⟩,
  ⟨4460604,4690769⟩,
  ⟨4460411,4690585⟩,
  ⟨4460219,4690401⟩,
  ⟨4460027,4690218⟩,
  ⟨4459834,4690034⟩,
  ⟨4459642,4689850⟩,
  ⟨4459450,4689667⟩,
  ⟨4459258,4689484⟩,
  ⟨4459066,4689300⟩,
  ⟨4458874,4689117⟩,
  ⟨4458683,4688934⟩,
  ⟨4458491,4688751⟩,
  ⟨4458299,4688568⟩,
  ⟨4458108,4688385⟩,
  ⟨4457916,4688202⟩
]

theorem screenB599700Block02208_02240 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02208 screenB599700Boundary02240 screenB599700Rows02208_02240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 2208 screenB599700Rows02208_02240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows02240_02272 : List CellEndpoint := [
  ⟨4457725,4688019⟩,
  ⟨4457533,4687836⟩,
  ⟨4457342,4687654⟩,
  ⟨4457151,4687471⟩,
  ⟨4456960,4687289⟩,
  ⟨4456769,4687106⟩,
  ⟨4456578,4686924⟩,
  ⟨4456387,4686742⟩,
  ⟨4456196,4686559⟩,
  ⟨4456006,4686377⟩,
  ⟨4455815,4686195⟩,
  ⟨4455624,4686013⟩,
  ⟨4455434,4685831⟩,
  ⟨4455244,4685649⟩,
  ⟨4455053,4685468⟩,
  ⟨4454863,4685286⟩,
  ⟨4454673,4685104⟩,
  ⟨4454483,4684923⟩,
  ⟨4454293,4684741⟩,
  ⟨4454103,4684560⟩,
  ⟨4453913,4684379⟩,
  ⟨4453723,4684197⟩,
  ⟨4453533,4684016⟩,
  ⟨4453344,4683835⟩,
  ⟨4453154,4683654⟩,
  ⟨4452965,4683473⟩,
  ⟨4452775,4683292⟩,
  ⟨4452586,4683112⟩,
  ⟨4452397,4682931⟩,
  ⟨4452208,4682750⟩,
  ⟨4452019,4682570⟩,
  ⟨4451830,4682389⟩
]

theorem screenB599700Block02240_02272 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02240 screenB599700Boundary02272 screenB599700Rows02240_02272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 2240 screenB599700Rows02240_02272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows02272_02304 : List CellEndpoint := [
  ⟨4451641,4682209⟩,
  ⟨4451452,4682028⟩,
  ⟨4451263,4681848⟩,
  ⟨4451074,4681668⟩,
  ⟨4450886,4681488⟩,
  ⟨4450697,4681308⟩,
  ⟨4450509,4681128⟩,
  ⟨4450320,4680948⟩,
  ⟨4450132,4680768⟩,
  ⟨4449944,4680588⟩,
  ⟨4449755,4680408⟩,
  ⟨4449567,4680229⟩,
  ⟨4449379,4680049⟩,
  ⟨4449191,4679870⟩,
  ⟨4449003,4679690⟩,
  ⟨4448816,4679511⟩,
  ⟨4448628,4679332⟩,
  ⟨4448440,4679152⟩,
  ⟨4448253,4678973⟩,
  ⟨4448065,4678794⟩,
  ⟨4447878,4678615⟩,
  ⟨4447690,4678436⟩,
  ⟨4447503,4678257⟩,
  ⟨4447316,4678079⟩,
  ⟨4447129,4677900⟩,
  ⟨4446941,4677721⟩,
  ⟨4446754,4677543⟩,
  ⟨4446568,4677364⟩,
  ⟨4446381,4677186⟩,
  ⟨4446194,4677008⟩,
  ⟨4446007,4676829⟩,
  ⟨4445821,4676651⟩
]

theorem screenB599700Block02272_02304 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02272 screenB599700Boundary02304 screenB599700Rows02272_02304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 2272 screenB599700Rows02272_02304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows02304_02336 : List CellEndpoint := [
  ⟨4445634,4676473⟩,
  ⟨4445448,4676295⟩,
  ⟨4445261,4676117⟩,
  ⟨4445075,4675939⟩,
  ⟨4444889,4675761⟩,
  ⟨4444702,4675583⟩,
  ⟨4444516,4675406⟩,
  ⟨4444330,4675228⟩,
  ⟨4444144,4675050⟩,
  ⟨4443958,4674873⟩,
  ⟨4443773,4674696⟩,
  ⟨4443587,4674518⟩,
  ⟨4443401,4674341⟩,
  ⟨4443216,4674164⟩,
  ⟨4443030,4673987⟩,
  ⟨4442845,4673809⟩,
  ⟨4442659,4673632⟩,
  ⟨4442474,4673456⟩,
  ⟨4442289,4673279⟩,
  ⟨4442104,4673102⟩,
  ⟨4441918,4672925⟩,
  ⟨4441733,4672749⟩,
  ⟨4441549,4672572⟩,
  ⟨4441364,4672395⟩,
  ⟨4441179,4672219⟩,
  ⟨4440994,4672043⟩,
  ⟨4440809,4671866⟩,
  ⟨4440625,4671690⟩,
  ⟨4440440,4671514⟩,
  ⟨4440256,4671338⟩,
  ⟨4440072,4671162⟩,
  ⟨4439887,4670986⟩
]

theorem screenB599700Block02304_02336 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02304 screenB599700Boundary02336 screenB599700Rows02304_02336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 2304 screenB599700Rows02304_02336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows02336_02368 : List CellEndpoint := [
  ⟨4439703,4670810⟩,
  ⟨4439519,4670634⟩,
  ⟨4439335,4670458⟩,
  ⟨4439151,4670283⟩,
  ⟨4438967,4670107⟩,
  ⟨4438783,4669932⟩,
  ⟨4438599,4669756⟩,
  ⟨4438416,4669581⟩,
  ⟨4438232,4669405⟩,
  ⟨4438048,4669230⟩,
  ⟨4437865,4669055⟩,
  ⟨4437681,4668880⟩,
  ⟨4437498,4668705⟩,
  ⟨4437315,4668530⟩,
  ⟨4437131,4668355⟩,
  ⟨4436948,4668180⟩,
  ⟨4436765,4668005⟩,
  ⟨4436582,4667830⟩,
  ⟨4436399,4667656⟩,
  ⟨4436216,4667481⟩,
  ⟨4436034,4667307⟩,
  ⟨4435851,4667132⟩,
  ⟨4435668,4666958⟩,
  ⟨4435486,4666784⟩,
  ⟨4435303,4666609⟩,
  ⟨4435121,4666435⟩,
  ⟨4434938,4666261⟩,
  ⟨4434756,4666087⟩,
  ⟨4434574,4665913⟩,
  ⟨4434392,4665739⟩,
  ⟨4434210,4665565⟩,
  ⟨4434028,4665392⟩
]

theorem screenB599700Block02336_02368 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02336 screenB599700Boundary02368 screenB599700Rows02336_02368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 2336 screenB599700Rows02336_02368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows02368_02400 : List CellEndpoint := [
  ⟨4433846,4665218⟩,
  ⟨4433664,4665044⟩,
  ⟨4433482,4664871⟩,
  ⟨4433300,4664697⟩,
  ⟨4433118,4664524⟩,
  ⟨4432937,4664350⟩,
  ⟨4432755,4664177⟩,
  ⟨4432574,4664004⟩,
  ⟨4432392,4663831⟩,
  ⟨4432211,4663658⟩,
  ⟨4432030,4663485⟩,
  ⟨4431849,4663312⟩,
  ⟨4431668,4663139⟩,
  ⟨4431487,4662966⟩,
  ⟨4431306,4662793⟩,
  ⟨4431125,4662620⟩,
  ⟨4430944,4662448⟩,
  ⟨4430763,4662275⟩,
  ⟨4430582,4662103⟩,
  ⟨4430402,4661930⟩,
  ⟨4430221,4661758⟩,
  ⟨4430041,4661586⟩,
  ⟨4429860,4661413⟩,
  ⟨4429680,4661241⟩,
  ⟨4429500,4661069⟩,
  ⟨4429319,4660897⟩,
  ⟨4429139,4660725⟩,
  ⟨4428959,4660553⟩,
  ⟨4428779,4660381⟩,
  ⟨4428599,4660210⟩,
  ⟨4428419,4660038⟩,
  ⟨4428239,4659866⟩
]

theorem screenB599700Block02368_02400 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02368 screenB599700Boundary02400 screenB599700Rows02368_02400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 2368 screenB599700Rows02368_02400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows02400_02432 : List CellEndpoint := [
  ⟨4428060,4659695⟩,
  ⟨4427880,4659523⟩,
  ⟨4427700,4659352⟩,
  ⟨4427521,4659180⟩,
  ⟨4427341,4659009⟩,
  ⟨4427162,4658838⟩,
  ⟨4426983,4658667⟩,
  ⟨4426803,4658496⟩,
  ⟨4426624,4658325⟩,
  ⟨4426445,4658154⟩,
  ⟨4426266,4657983⟩,
  ⟨4426087,4657812⟩,
  ⟨4425908,4657641⟩,
  ⟨4425729,4657470⟩,
  ⟨4425550,4657300⟩,
  ⟨4425372,4657129⟩,
  ⟨4425193,4656958⟩,
  ⟨4425014,4656788⟩,
  ⟨4424836,4656618⟩,
  ⟨4424657,4656447⟩,
  ⟨4424479,4656277⟩,
  ⟨4424301,4656107⟩,
  ⟨4424122,4655937⟩,
  ⟨4423944,4655767⟩,
  ⟨4423766,4655597⟩,
  ⟨4423588,4655427⟩,
  ⟨4423410,4655257⟩,
  ⟨4423232,4655087⟩,
  ⟨4423054,4654917⟩,
  ⟨4422877,4654747⟩,
  ⟨4422699,4654578⟩,
  ⟨4422521,4654408⟩
]

theorem screenB599700Block02400_02432 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02400 screenB599700Boundary02432 screenB599700Rows02400_02432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 2400 screenB599700Rows02400_02432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows02432_02464 : List CellEndpoint := [
  ⟨4422344,4654239⟩,
  ⟨4422166,4654069⟩,
  ⟨4421989,4653900⟩,
  ⟨4421811,4653731⟩,
  ⟨4421634,4653561⟩,
  ⟨4421457,4653392⟩,
  ⟨4421279,4653223⟩,
  ⟨4421102,4653054⟩,
  ⟨4420925,4652885⟩,
  ⟨4420748,4652716⟩,
  ⟨4420571,4652547⟩,
  ⟨4420395,4652379⟩,
  ⟨4420218,4652210⟩,
  ⟨4420041,4652041⟩,
  ⟨4419864,4651873⟩,
  ⟨4419688,4651704⟩,
  ⟨4419511,4651536⟩,
  ⟨4419335,4651367⟩,
  ⟨4419158,4651199⟩,
  ⟨4418982,4651030⟩,
  ⟨4418806,4650862⟩,
  ⟨4418630,4650694⟩,
  ⟨4418453,4650526⟩,
  ⟨4418277,4650358⟩,
  ⟨4418101,4650190⟩,
  ⟨4417925,4650022⟩,
  ⟨4417749,4649854⟩,
  ⟨4417574,4649686⟩,
  ⟨4417398,4649519⟩,
  ⟨4417222,4649351⟩,
  ⟨4417047,4649183⟩,
  ⟨4416871,4649016⟩
]

theorem screenB599700Block02432_02464 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02432 screenB599700Boundary02464 screenB599700Rows02432_02464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 2432 screenB599700Rows02432_02464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows02464_02496 : List CellEndpoint := [
  ⟨4416696,4648848⟩,
  ⟨4416520,4648681⟩,
  ⟨4416345,4648514⟩,
  ⟨4416170,4648346⟩,
  ⟨4415994,4648179⟩,
  ⟨4415819,4648012⟩,
  ⟨4415644,4647845⟩,
  ⟨4415469,4647678⟩,
  ⟨4415294,4647511⟩,
  ⟨4415119,4647344⟩,
  ⟨4414944,4647177⟩,
  ⟨4414769,4647010⟩,
  ⟨4414595,4646844⟩,
  ⟨4414420,4646677⟩,
  ⟨4414246,4646510⟩,
  ⟨4414071,4646344⟩,
  ⟨4413897,4646177⟩,
  ⟨4413722,4646011⟩,
  ⟨4413548,4645844⟩,
  ⟨4413374,4645678⟩,
  ⟨4413199,4645512⟩,
  ⟨4413025,4645346⟩,
  ⟨4412851,4645180⟩,
  ⟨4412677,4645014⟩,
  ⟨4412503,4644848⟩,
  ⟨4412329,4644682⟩,
  ⟨4412155,4644516⟩,
  ⟨4411982,4644350⟩,
  ⟨4411808,4644184⟩,
  ⟨4411634,4644019⟩,
  ⟨4411461,4643853⟩,
  ⟨4411287,4643687⟩
]

theorem screenB599700Block02464_02496 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02464 screenB599700Boundary02496 screenB599700Rows02464_02496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 2464 screenB599700Rows02464_02496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows02496_02528 : List CellEndpoint := [
  ⟨4411114,4643522⟩,
  ⟨4410941,4643356⟩,
  ⟨4410767,4643191⟩,
  ⟨4410594,4643026⟩,
  ⟨4410421,4642860⟩,
  ⟨4410248,4642695⟩,
  ⟨4410075,4642530⟩,
  ⟨4409902,4642365⟩,
  ⟨4409729,4642200⟩,
  ⟨4409556,4642035⟩,
  ⟨4409383,4641870⟩,
  ⟨4409210,4641705⟩,
  ⟨4409038,4641541⟩,
  ⟨4408865,4641376⟩,
  ⟨4408692,4641211⟩,
  ⟨4408520,4641047⟩,
  ⟨4408347,4640882⟩,
  ⟨4408175,4640718⟩,
  ⟨4408003,4640553⟩,
  ⟨4407831,4640389⟩,
  ⟨4407658,4640225⟩,
  ⟨4407486,4640060⟩,
  ⟨4407314,4639896⟩,
  ⟨4407142,4639732⟩,
  ⟨4406970,4639568⟩,
  ⟨4406798,4639404⟩,
  ⟨4406627,4639240⟩,
  ⟨4406455,4639076⟩,
  ⟨4406283,4638912⟩,
  ⟨4406111,4638749⟩,
  ⟨4405940,4638585⟩,
  ⟨4405768,4638421⟩
]

theorem screenB599700Block02496_02528 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02496 screenB599700Boundary02528 screenB599700Rows02496_02528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 2496 screenB599700Rows02496_02528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows02528_02560 : List CellEndpoint := [
  ⟨4405597,4638258⟩,
  ⟨4405426,4638094⟩,
  ⟨4405254,4637931⟩,
  ⟨4405083,4637767⟩,
  ⟨4404912,4637604⟩,
  ⟨4404741,4637441⟩,
  ⟨4404570,4637277⟩,
  ⟨4404399,4637114⟩,
  ⟨4404228,4636951⟩,
  ⟨4404057,4636788⟩,
  ⟨4403886,4636625⟩,
  ⟨4403715,4636462⟩,
  ⟨4403544,4636299⟩,
  ⟨4403374,4636137⟩,
  ⟨4403203,4635974⟩,
  ⟨4403033,4635811⟩,
  ⟨4402862,4635648⟩,
  ⟨4402692,4635486⟩,
  ⟨4402522,4635323⟩,
  ⟨4402351,4635161⟩,
  ⟨4402181,4634999⟩,
  ⟨4402011,4634836⟩,
  ⟨4401841,4634674⟩,
  ⟨4401671,4634512⟩,
  ⟨4401501,4634350⟩,
  ⟨4401331,4634187⟩,
  ⟨4401161,4634025⟩,
  ⟨4400991,4633863⟩,
  ⟨4400821,4633701⟩,
  ⟨4400652,4633540⟩,
  ⟨4400482,4633378⟩,
  ⟨4400313,4633216⟩
]

theorem screenB599700Block02528_02560 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02528 screenB599700Boundary02560 screenB599700Rows02528_02560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 2528 screenB599700Rows02528_02560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows02560_02592 : List CellEndpoint := [
  ⟨4400143,4633054⟩,
  ⟨4399974,4632893⟩,
  ⟨4399804,4632731⟩,
  ⟨4399635,4632570⟩,
  ⟨4399466,4632408⟩,
  ⟨4399297,4632247⟩,
  ⟨4399127,4632085⟩,
  ⟨4398958,4631924⟩,
  ⟨4398789,4631763⟩,
  ⟨4398620,4631602⟩,
  ⟨4398452,4631440⟩,
  ⟨4398283,4631279⟩,
  ⟨4398114,4631118⟩,
  ⟨4397945,4630957⟩,
  ⟨4397777,4630797⟩,
  ⟨4397608,4630636⟩,
  ⟨4397439,4630475⟩,
  ⟨4397271,4630314⟩,
  ⟨4397103,4630154⟩,
  ⟨4396934,4629993⟩,
  ⟨4396766,4629832⟩,
  ⟨4396598,4629672⟩,
  ⟨4396429,4629511⟩,
  ⟨4396261,4629351⟩,
  ⟨4396093,4629191⟩,
  ⟨4395925,4629030⟩,
  ⟨4395757,4628870⟩,
  ⟨4395589,4628710⟩,
  ⟨4395422,4628550⟩,
  ⟨4395254,4628390⟩,
  ⟨4395086,4628230⟩,
  ⟨4394919,4628070⟩
]

theorem screenB599700Block02560_02592 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02560 screenB599700Boundary02592 screenB599700Rows02560_02592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 2560 screenB599700Rows02560_02592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows02592_02624 : List CellEndpoint := [
  ⟨4394751,4627910⟩,
  ⟨4394583,4627750⟩,
  ⟨4394416,4627591⟩,
  ⟨4394249,4627431⟩,
  ⟨4394081,4627271⟩,
  ⟨4393914,4627112⟩,
  ⟨4393747,4626952⟩,
  ⟨4393579,4626793⟩,
  ⟨4393412,4626633⟩,
  ⟨4393245,4626474⟩,
  ⟨4393078,4626315⟩,
  ⟨4392911,4626155⟩,
  ⟨4392744,4625996⟩,
  ⟨4392578,4625837⟩,
  ⟨4392411,4625678⟩,
  ⟨4392244,4625519⟩,
  ⟨4392078,4625360⟩,
  ⟨4391911,4625201⟩,
  ⟨4391744,4625042⟩,
  ⟨4391578,4624883⟩,
  ⟨4391412,4624725⟩,
  ⟨4391245,4624566⟩,
  ⟨4391079,4624407⟩,
  ⟨4390913,4624249⟩,
  ⟨4390746,4624090⟩,
  ⟨4390580,4623932⟩,
  ⟨4390414,4623773⟩,
  ⟨4390248,4623615⟩,
  ⟨4390082,4623457⟩,
  ⟨4389916,4623298⟩,
  ⟨4389750,4623140⟩,
  ⟨4389585,4622982⟩
]

theorem screenB599700Block02592_02624 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02592 screenB599700Boundary02624 screenB599700Rows02592_02624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 2592 screenB599700Rows02592_02624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows02624_02656 : List CellEndpoint := [
  ⟨4389419,4622824⟩,
  ⟨4389253,4622666⟩,
  ⟨4389088,4622508⟩,
  ⟨4388922,4622350⟩,
  ⟨4388757,4622192⟩,
  ⟨4388591,4622035⟩,
  ⟨4388426,4621877⟩,
  ⟨4388260,4621719⟩,
  ⟨4388095,4621561⟩,
  ⟨4387930,4621404⟩,
  ⟨4387765,4621246⟩,
  ⟨4387600,4621089⟩,
  ⟨4387435,4620931⟩,
  ⟨4387270,4620774⟩,
  ⟨4387105,4620617⟩,
  ⟨4386940,4620460⟩,
  ⟨4386775,4620302⟩,
  ⟨4386610,4620145⟩,
  ⟨4386446,4619988⟩,
  ⟨4386281,4619831⟩,
  ⟨4386116,4619674⟩,
  ⟨4385952,4619517⟩,
  ⟨4385787,4619360⟩,
  ⟨4385623,4619203⟩,
  ⟨4385459,4619047⟩,
  ⟨4385294,4618890⟩,
  ⟨4385130,4618733⟩,
  ⟨4384966,4618577⟩,
  ⟨4384802,4618420⟩,
  ⟨4384638,4618264⟩,
  ⟨4384474,4618107⟩,
  ⟨4384310,4617951⟩
]

theorem screenB599700Block02624_02656 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02624 screenB599700Boundary02656 screenB599700Rows02624_02656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 2624 screenB599700Rows02624_02656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows02656_02688 : List CellEndpoint := [
  ⟨4384146,4617795⟩,
  ⟨4383982,4617638⟩,
  ⟨4383818,4617482⟩,
  ⟨4383654,4617326⟩,
  ⟨4383491,4617170⟩,
  ⟨4383327,4617014⟩,
  ⟨4383163,4616858⟩,
  ⟨4383000,4616702⟩,
  ⟨4382836,4616546⟩,
  ⟨4382673,4616390⟩,
  ⟨4382510,4616234⟩,
  ⟨4382346,4616078⟩,
  ⟨4382183,4615923⟩,
  ⟨4382020,4615767⟩,
  ⟨4381857,4615612⟩,
  ⟨4381694,4615456⟩,
  ⟨4381531,4615301⟩,
  ⟨4381368,4615145⟩,
  ⟨4381205,4614990⟩,
  ⟨4381042,4614834⟩,
  ⟨4380879,4614679⟩,
  ⟨4380716,4614524⟩,
  ⟨4380554,4614369⟩,
  ⟨4380391,4614214⟩,
  ⟨4380229,4614059⟩,
  ⟨4380066,4613904⟩,
  ⟨4379904,4613749⟩,
  ⟨4379741,4613594⟩,
  ⟨4379579,4613439⟩,
  ⟨4379417,4613284⟩,
  ⟨4379254,4613130⟩,
  ⟨4379092,4612975⟩
]

theorem screenB599700Block02656_02688 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02656 screenB599700Boundary02688 screenB599700Rows02656_02688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 2656 screenB599700Rows02656_02688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows02688_02720 : List CellEndpoint := [
  ⟨4378930,4612820⟩,
  ⟨4378768,4612666⟩,
  ⟨4378606,4612511⟩,
  ⟨4378444,4612357⟩,
  ⟨4378282,4612202⟩,
  ⟨4378120,4612048⟩,
  ⟨4377958,4611894⟩,
  ⟨4377797,4611739⟩,
  ⟨4377635,4611585⟩,
  ⟨4377473,4611431⟩,
  ⟨4377312,4611277⟩,
  ⟨4377150,4611123⟩,
  ⟨4376989,4610969⟩,
  ⟨4376827,4610815⟩,
  ⟨4376666,4610661⟩,
  ⟨4376504,4610507⟩,
  ⟨4376343,4610353⟩,
  ⟨4376182,4610200⟩,
  ⟨4376021,4610046⟩,
  ⟨4375860,4609892⟩,
  ⟨4375699,4609739⟩,
  ⟨4375538,4609585⟩,
  ⟨4375377,4609432⟩,
  ⟨4375216,4609278⟩,
  ⟨4375055,4609125⟩,
  ⟨4374894,4608972⟩,
  ⟨4374733,4608818⟩,
  ⟨4374573,4608665⟩,
  ⟨4374412,4608512⟩,
  ⟨4374252,4608359⟩,
  ⟨4374091,4608206⟩,
  ⟨4373931,4608053⟩
]

theorem screenB599700Block02688_02720 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02688 screenB599700Boundary02720 screenB599700Rows02688_02720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 2688 screenB599700Rows02688_02720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows02720_02752 : List CellEndpoint := [
  ⟨4373770,4607900⟩,
  ⟨4373610,4607747⟩,
  ⟨4373450,4607594⟩,
  ⟨4373289,4607441⟩,
  ⟨4373129,4607289⟩,
  ⟨4372969,4607136⟩,
  ⟨4372809,4606983⟩,
  ⟨4372649,4606831⟩,
  ⟨4372489,4606678⟩,
  ⟨4372329,4606526⟩,
  ⟨4372169,4606373⟩,
  ⟨4372009,4606221⟩,
  ⟨4371850,4606069⟩,
  ⟨4371690,4605916⟩,
  ⟨4371530,4605764⟩,
  ⟨4371371,4605612⟩,
  ⟨4371211,4605460⟩,
  ⟨4371052,4605308⟩,
  ⟨4370892,4605156⟩,
  ⟨4370733,4605004⟩,
  ⟨4370573,4604852⟩,
  ⟨4370414,4604700⟩,
  ⟨4370255,4604548⟩,
  ⟨4370096,4604396⟩,
  ⟨4369937,4604244⟩,
  ⟨4369777,4604093⟩,
  ⟨4369618,4603941⟩,
  ⟨4369459,4603790⟩,
  ⟨4369301,4603638⟩,
  ⟨4369142,4603487⟩,
  ⟨4368983,4603335⟩,
  ⟨4368824,4603184⟩
]

theorem screenB599700Block02720_02752 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02720 screenB599700Boundary02752 screenB599700Rows02720_02752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 2720 screenB599700Rows02720_02752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows02752_02784 : List CellEndpoint := [
  ⟨4368665,4603032⟩,
  ⟨4368507,4602881⟩,
  ⟨4368348,4602730⟩,
  ⟨4368190,4602579⟩,
  ⟨4368031,4602428⟩,
  ⟨4367873,4602277⟩,
  ⟨4367714,4602126⟩,
  ⟨4367556,4601975⟩,
  ⟨4367398,4601824⟩,
  ⟨4367239,4601673⟩,
  ⟨4367081,4601522⟩,
  ⟨4366923,4601371⟩,
  ⟨4366765,4601221⟩,
  ⟨4366607,4601070⟩,
  ⟨4366449,4600919⟩,
  ⟨4366291,4600769⟩,
  ⟨4366133,4600618⟩,
  ⟨4365975,4600468⟩,
  ⟨4365818,4600317⟩,
  ⟨4365660,4600167⟩,
  ⟨4365502,4600017⟩,
  ⟨4365345,4599866⟩,
  ⟨4365187,4599716⟩,
  ⟨4365030,4599566⟩,
  ⟨4364872,4599416⟩,
  ⟨4364715,4599266⟩,
  ⟨4364557,4599116⟩,
  ⟨4364400,4598966⟩,
  ⟨4364243,4598816⟩,
  ⟨4364086,4598666⟩,
  ⟨4363928,4598516⟩,
  ⟨4363771,4598366⟩
]

theorem screenB599700Block02752_02784 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02752 screenB599700Boundary02784 screenB599700Rows02752_02784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 2752 screenB599700Rows02752_02784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows02784_02816 : List CellEndpoint := [
  ⟨4363614,4598217⟩,
  ⟨4363457,4598067⟩,
  ⟨4363300,4597917⟩,
  ⟨4363143,4597768⟩,
  ⟨4362987,4597618⟩,
  ⟨4362830,4597469⟩,
  ⟨4362673,4597319⟩,
  ⟨4362516,4597170⟩,
  ⟨4362360,4597021⟩,
  ⟨4362203,4596871⟩,
  ⟨4362047,4596722⟩,
  ⟨4361890,4596573⟩,
  ⟨4361734,4596424⟩,
  ⟨4361577,4596275⟩,
  ⟨4361421,4596126⟩,
  ⟨4361265,4595977⟩,
  ⟨4361108,4595828⟩,
  ⟨4360952,4595679⟩,
  ⟨4360796,4595530⟩,
  ⟨4360640,4595381⟩,
  ⟨4360484,4595232⟩,
  ⟨4360328,4595084⟩,
  ⟨4360172,4594935⟩,
  ⟨4360016,4594786⟩,
  ⟨4359860,4594638⟩,
  ⟨4359704,4594489⟩,
  ⟨4359549,4594341⟩,
  ⟨4359393,4594192⟩,
  ⟨4359237,4594044⟩,
  ⟨4359082,4593896⟩,
  ⟨4358926,4593748⟩,
  ⟨4358771,4593599⟩
]

theorem screenB599700Block02784_02816 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02784 screenB599700Boundary02816 screenB599700Rows02784_02816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 2784 screenB599700Rows02784_02816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows02816_02848 : List CellEndpoint := [
  ⟨4358615,4593451⟩,
  ⟨4358460,4593303⟩,
  ⟨4358305,4593155⟩,
  ⟨4358149,4593007⟩,
  ⟨4357994,4592859⟩,
  ⟨4357839,4592711⟩,
  ⟨4357684,4592563⟩,
  ⟨4357529,4592415⟩,
  ⟨4357374,4592268⟩,
  ⟨4357219,4592120⟩,
  ⟨4357064,4591972⟩,
  ⟨4356909,4591824⟩,
  ⟨4356754,4591677⟩,
  ⟨4356599,4591529⟩,
  ⟨4356445,4591382⟩,
  ⟨4356290,4591234⟩,
  ⟨4356135,4591087⟩,
  ⟨4355981,4590940⟩,
  ⟨4355826,4590792⟩,
  ⟨4355672,4590645⟩,
  ⟨4355517,4590498⟩,
  ⟨4355363,4590351⟩,
  ⟨4355209,4590204⟩,
  ⟨4355054,4590057⟩,
  ⟨4354900,4589910⟩,
  ⟨4354746,4589763⟩,
  ⟨4354592,4589616⟩,
  ⟨4354438,4589469⟩,
  ⟨4354284,4589322⟩,
  ⟨4354130,4589175⟩,
  ⟨4353976,4589028⟩,
  ⟨4353822,4588882⟩
]

theorem screenB599700Block02816_02848 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02816 screenB599700Boundary02848 screenB599700Rows02816_02848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 2816 screenB599700Rows02816_02848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows02848_02880 : List CellEndpoint := [
  ⟨4353668,4588735⟩,
  ⟨4353514,4588588⟩,
  ⟨4353360,4588442⟩,
  ⟨4353207,4588295⟩,
  ⟨4353053,4588149⟩,
  ⟨4352899,4588003⟩,
  ⟨4352746,4587856⟩,
  ⟨4352592,4587710⟩,
  ⟨4352439,4587564⟩,
  ⟨4352286,4587417⟩,
  ⟨4352132,4587271⟩,
  ⟨4351979,4587125⟩,
  ⟨4351826,4586979⟩,
  ⟨4351672,4586833⟩,
  ⟨4351519,4586687⟩,
  ⟨4351366,4586541⟩,
  ⟨4351213,4586395⟩,
  ⟨4351060,4586249⟩,
  ⟨4350907,4586104⟩,
  ⟨4350754,4585958⟩,
  ⟨4350601,4585812⟩,
  ⟨4350449,4585666⟩,
  ⟨4350296,4585521⟩,
  ⟨4350143,4585375⟩,
  ⟨4349990,4585230⟩,
  ⟨4349838,4585084⟩,
  ⟨4349685,4584939⟩,
  ⟨4349533,4584793⟩,
  ⟨4349380,4584648⟩,
  ⟨4349228,4584503⟩,
  ⟨4349075,4584358⟩,
  ⟨4348923,4584212⟩
]

theorem screenB599700Block02848_02880 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02848 screenB599700Boundary02880 screenB599700Rows02848_02880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 2848 screenB599700Rows02848_02880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows02880_02912 : List CellEndpoint := [
  ⟨4348771,4584067⟩,
  ⟨4348618,4583922⟩,
  ⟨4348466,4583777⟩,
  ⟨4348314,4583632⟩,
  ⟨4348162,4583487⟩,
  ⟨4348010,4583342⟩,
  ⟨4347858,4583197⟩,
  ⟨4347706,4583053⟩,
  ⟨4347554,4582908⟩,
  ⟨4347402,4582763⟩,
  ⟨4347250,4582618⟩,
  ⟨4347099,4582474⟩,
  ⟨4346947,4582329⟩,
  ⟨4346795,4582185⟩,
  ⟨4346644,4582040⟩,
  ⟨4346492,4581896⟩,
  ⟨4346341,4581751⟩,
  ⟨4346189,4581607⟩,
  ⟨4346038,4581462⟩,
  ⟨4345886,4581318⟩,
  ⟨4345735,4581174⟩,
  ⟨4345584,4581030⟩,
  ⟨4345432,4580886⟩,
  ⟨4345281,4580742⟩,
  ⟨4345130,4580598⟩,
  ⟨4344979,4580454⟩,
  ⟨4344828,4580310⟩,
  ⟨4344677,4580166⟩,
  ⟨4344526,4580022⟩,
  ⟨4344375,4579878⟩,
  ⟨4344224,4579734⟩,
  ⟨4344073,4579590⟩
]

theorem screenB599700Block02880_02912 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02880 screenB599700Boundary02912 screenB599700Rows02880_02912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 2880 screenB599700Rows02880_02912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows02912_02944 : List CellEndpoint := [
  ⟨4343923,4579447⟩,
  ⟨4343772,4579303⟩,
  ⟨4343621,4579160⟩,
  ⟨4343470,4579016⟩,
  ⟨4343320,4578872⟩,
  ⟨4343169,4578729⟩,
  ⟨4343019,4578586⟩,
  ⟨4342868,4578442⟩,
  ⟨4342718,4578299⟩,
  ⟨4342568,4578156⟩,
  ⟨4342417,4578012⟩,
  ⟨4342267,4577869⟩,
  ⟨4342117,4577726⟩,
  ⟨4341967,4577583⟩,
  ⟨4341817,4577440⟩,
  ⟨4341667,4577297⟩,
  ⟨4341517,4577154⟩,
  ⟨4341367,4577011⟩,
  ⟨4341217,4576868⟩,
  ⟨4341067,4576725⟩,
  ⟨4340917,4576583⟩,
  ⟨4340767,4576440⟩,
  ⟨4340617,4576297⟩,
  ⟨4340468,4576154⟩,
  ⟨4340318,4576012⟩,
  ⟨4340168,4575869⟩,
  ⟨4340019,4575727⟩,
  ⟨4339869,4575584⟩,
  ⟨4339720,4575442⟩,
  ⟨4339570,4575299⟩,
  ⟨4339421,4575157⟩,
  ⟨4339272,4575015⟩
]

theorem screenB599700Block02912_02944 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02912 screenB599700Boundary02944 screenB599700Rows02912_02944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 2912 screenB599700Rows02912_02944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows02944_02976 : List CellEndpoint := [
  ⟨4339122,4574873⟩,
  ⟨4338973,4574730⟩,
  ⟨4338824,4574588⟩,
  ⟨4338675,4574446⟩,
  ⟨4338526,4574304⟩,
  ⟨4338377,4574162⟩,
  ⟨4338228,4574020⟩,
  ⟨4338079,4573878⟩,
  ⟨4337930,4573736⟩,
  ⟨4337781,4573594⟩,
  ⟨4337632,4573452⟩,
  ⟨4337483,4573311⟩,
  ⟨4337335,4573169⟩,
  ⟨4337186,4573027⟩,
  ⟨4337037,4572886⟩,
  ⟨4336889,4572744⟩,
  ⟨4336740,4572602⟩,
  ⟨4336592,4572461⟩,
  ⟨4336443,4572319⟩,
  ⟨4336295,4572178⟩,
  ⟨4336146,4572037⟩,
  ⟨4335998,4571895⟩,
  ⟨4335850,4571754⟩,
  ⟨4335702,4571613⟩,
  ⟨4335553,4571472⟩,
  ⟨4335405,4571330⟩,
  ⟨4335257,4571189⟩,
  ⟨4335109,4571048⟩,
  ⟨4334961,4570907⟩,
  ⟨4334813,4570766⟩,
  ⟨4334665,4570625⟩,
  ⟨4334517,4570484⟩
]

theorem screenB599700Block02944_02976 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02944 screenB599700Boundary02976 screenB599700Rows02944_02976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 2944 screenB599700Rows02944_02976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows02976_03008 : List CellEndpoint := [
  ⟨4334370,4570344⟩,
  ⟨4334222,4570203⟩,
  ⟨4334074,4570062⟩,
  ⟨4333926,4569921⟩,
  ⟨4333779,4569781⟩,
  ⟨4333631,4569640⟩,
  ⟨4333483,4569499⟩,
  ⟨4333336,4569359⟩,
  ⟨4333189,4569218⟩,
  ⟨4333041,4569078⟩,
  ⟨4332894,4568937⟩,
  ⟨4332746,4568797⟩,
  ⟨4332599,4568657⟩,
  ⟨4332452,4568516⟩,
  ⟨4332305,4568376⟩,
  ⟨4332157,4568236⟩,
  ⟨4332010,4568096⟩,
  ⟨4331863,4567956⟩,
  ⟨4331716,4567816⟩,
  ⟨4331569,4567676⟩,
  ⟨4331422,4567536⟩,
  ⟨4331275,4567396⟩,
  ⟨4331129,4567256⟩,
  ⟨4330982,4567116⟩,
  ⟨4330835,4566976⟩,
  ⟨4330688,4566836⟩,
  ⟨4330542,4566697⟩,
  ⟨4330395,4566557⟩,
  ⟨4330249,4566417⟩,
  ⟨4330102,4566278⟩,
  ⟨4329956,4566138⟩,
  ⟨4329809,4565998⟩
]

theorem screenB599700Block02976_03008 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02976 screenB599700Boundary03008 screenB599700Rows02976_03008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 2976 screenB599700Rows02976_03008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows03008_03040 : List CellEndpoint := [
  ⟨4329663,4565859⟩,
  ⟨4329516,4565720⟩,
  ⟨4329370,4565580⟩,
  ⟨4329224,4565441⟩,
  ⟨4329078,4565302⟩,
  ⟨4328931,4565162⟩,
  ⟨4328785,4565023⟩,
  ⟨4328639,4564884⟩,
  ⟨4328493,4564745⟩,
  ⟨4328347,4564606⟩,
  ⟨4328201,4564467⟩,
  ⟨4328055,4564328⟩,
  ⟨4327909,4564189⟩,
  ⟨4327763,4564050⟩,
  ⟨4327618,4563911⟩,
  ⟨4327472,4563772⟩,
  ⟨4327326,4563633⟩,
  ⟨4327181,4563494⟩,
  ⟨4327035,4563356⟩,
  ⟨4326889,4563217⟩,
  ⟨4326744,4563078⟩,
  ⟨4326598,4562940⟩,
  ⟨4326453,4562801⟩,
  ⟨4326308,4562663⟩,
  ⟨4326162,4562524⟩,
  ⟨4326017,4562386⟩,
  ⟨4325872,4562247⟩,
  ⟨4325726,4562109⟩,
  ⟨4325581,4561971⟩,
  ⟨4325436,4561832⟩,
  ⟨4325291,4561694⟩,
  ⟨4325146,4561556⟩
]

theorem screenB599700Block03008_03040 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03008 screenB599700Boundary03040 screenB599700Rows03008_03040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 3008 screenB599700Rows03008_03040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows03040_03072 : List CellEndpoint := [
  ⟨4325001,4561418⟩,
  ⟨4324856,4561280⟩,
  ⟨4324711,4561142⟩,
  ⟨4324566,4561004⟩,
  ⟨4324421,4560866⟩,
  ⟨4324277,4560728⟩,
  ⟨4324132,4560590⟩,
  ⟨4323987,4560452⟩,
  ⟨4323843,4560314⟩,
  ⟨4323698,4560177⟩,
  ⟨4323553,4560039⟩,
  ⟨4323409,4559901⟩,
  ⟨4323264,4559763⟩,
  ⟨4323120,4559626⟩,
  ⟨4322976,4559488⟩,
  ⟨4322831,4559351⟩,
  ⟨4322687,4559213⟩,
  ⟨4322543,4559076⟩,
  ⟨4322398,4558939⟩,
  ⟨4322254,4558801⟩,
  ⟨4322110,4558664⟩,
  ⟨4321966,4558527⟩,
  ⟨4321822,4558389⟩,
  ⟨4321678,4558252⟩,
  ⟨4321534,4558115⟩,
  ⟨4321390,4557978⟩,
  ⟨4321246,4557841⟩,
  ⟨4321102,4557704⟩,
  ⟨4320958,4557567⟩,
  ⟨4320815,4557430⟩,
  ⟨4320671,4557293⟩,
  ⟨4320527,4557156⟩
]

theorem screenB599700Block03040_03072 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03040 screenB599700Boundary03072 screenB599700Rows03040_03072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 3040 screenB599700Rows03040_03072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows02048_02112 : List CellEndpoint := screenB599700Rows02048_02080++screenB599700Rows02080_02112
theorem screenB599700Block02048_02112 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02048 screenB599700Boundary02112 screenB599700Rows02048_02112 :=
  screenB599700Block02048_02080.append screenB599700Block02080_02112

def screenB599700Rows02112_02176 : List CellEndpoint := screenB599700Rows02112_02144++screenB599700Rows02144_02176
theorem screenB599700Block02112_02176 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02112 screenB599700Boundary02176 screenB599700Rows02112_02176 :=
  screenB599700Block02112_02144.append screenB599700Block02144_02176

def screenB599700Rows02048_02176 : List CellEndpoint := screenB599700Rows02048_02112++screenB599700Rows02112_02176
theorem screenB599700Block02048_02176 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02048 screenB599700Boundary02176 screenB599700Rows02048_02176 :=
  screenB599700Block02048_02112.append screenB599700Block02112_02176

def screenB599700Rows02176_02240 : List CellEndpoint := screenB599700Rows02176_02208++screenB599700Rows02208_02240
theorem screenB599700Block02176_02240 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02176 screenB599700Boundary02240 screenB599700Rows02176_02240 :=
  screenB599700Block02176_02208.append screenB599700Block02208_02240

def screenB599700Rows02240_02304 : List CellEndpoint := screenB599700Rows02240_02272++screenB599700Rows02272_02304
theorem screenB599700Block02240_02304 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02240 screenB599700Boundary02304 screenB599700Rows02240_02304 :=
  screenB599700Block02240_02272.append screenB599700Block02272_02304

def screenB599700Rows02176_02304 : List CellEndpoint := screenB599700Rows02176_02240++screenB599700Rows02240_02304
theorem screenB599700Block02176_02304 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02176 screenB599700Boundary02304 screenB599700Rows02176_02304 :=
  screenB599700Block02176_02240.append screenB599700Block02240_02304

def screenB599700Rows02048_02304 : List CellEndpoint := screenB599700Rows02048_02176++screenB599700Rows02176_02304
theorem screenB599700Block02048_02304 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02048 screenB599700Boundary02304 screenB599700Rows02048_02304 :=
  screenB599700Block02048_02176.append screenB599700Block02176_02304

def screenB599700Rows02304_02368 : List CellEndpoint := screenB599700Rows02304_02336++screenB599700Rows02336_02368
theorem screenB599700Block02304_02368 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02304 screenB599700Boundary02368 screenB599700Rows02304_02368 :=
  screenB599700Block02304_02336.append screenB599700Block02336_02368

def screenB599700Rows02368_02432 : List CellEndpoint := screenB599700Rows02368_02400++screenB599700Rows02400_02432
theorem screenB599700Block02368_02432 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02368 screenB599700Boundary02432 screenB599700Rows02368_02432 :=
  screenB599700Block02368_02400.append screenB599700Block02400_02432

def screenB599700Rows02304_02432 : List CellEndpoint := screenB599700Rows02304_02368++screenB599700Rows02368_02432
theorem screenB599700Block02304_02432 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02304 screenB599700Boundary02432 screenB599700Rows02304_02432 :=
  screenB599700Block02304_02368.append screenB599700Block02368_02432

def screenB599700Rows02432_02496 : List CellEndpoint := screenB599700Rows02432_02464++screenB599700Rows02464_02496
theorem screenB599700Block02432_02496 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02432 screenB599700Boundary02496 screenB599700Rows02432_02496 :=
  screenB599700Block02432_02464.append screenB599700Block02464_02496

def screenB599700Rows02496_02560 : List CellEndpoint := screenB599700Rows02496_02528++screenB599700Rows02528_02560
theorem screenB599700Block02496_02560 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02496 screenB599700Boundary02560 screenB599700Rows02496_02560 :=
  screenB599700Block02496_02528.append screenB599700Block02528_02560

def screenB599700Rows02432_02560 : List CellEndpoint := screenB599700Rows02432_02496++screenB599700Rows02496_02560
theorem screenB599700Block02432_02560 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02432 screenB599700Boundary02560 screenB599700Rows02432_02560 :=
  screenB599700Block02432_02496.append screenB599700Block02496_02560

def screenB599700Rows02304_02560 : List CellEndpoint := screenB599700Rows02304_02432++screenB599700Rows02432_02560
theorem screenB599700Block02304_02560 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02304 screenB599700Boundary02560 screenB599700Rows02304_02560 :=
  screenB599700Block02304_02432.append screenB599700Block02432_02560

def screenB599700Rows02048_02560 : List CellEndpoint := screenB599700Rows02048_02304++screenB599700Rows02304_02560
theorem screenB599700Block02048_02560 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02048 screenB599700Boundary02560 screenB599700Rows02048_02560 :=
  screenB599700Block02048_02304.append screenB599700Block02304_02560

def screenB599700Rows02560_02624 : List CellEndpoint := screenB599700Rows02560_02592++screenB599700Rows02592_02624
theorem screenB599700Block02560_02624 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02560 screenB599700Boundary02624 screenB599700Rows02560_02624 :=
  screenB599700Block02560_02592.append screenB599700Block02592_02624

def screenB599700Rows02624_02688 : List CellEndpoint := screenB599700Rows02624_02656++screenB599700Rows02656_02688
theorem screenB599700Block02624_02688 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02624 screenB599700Boundary02688 screenB599700Rows02624_02688 :=
  screenB599700Block02624_02656.append screenB599700Block02656_02688

def screenB599700Rows02560_02688 : List CellEndpoint := screenB599700Rows02560_02624++screenB599700Rows02624_02688
theorem screenB599700Block02560_02688 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02560 screenB599700Boundary02688 screenB599700Rows02560_02688 :=
  screenB599700Block02560_02624.append screenB599700Block02624_02688

def screenB599700Rows02688_02752 : List CellEndpoint := screenB599700Rows02688_02720++screenB599700Rows02720_02752
theorem screenB599700Block02688_02752 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02688 screenB599700Boundary02752 screenB599700Rows02688_02752 :=
  screenB599700Block02688_02720.append screenB599700Block02720_02752

def screenB599700Rows02752_02816 : List CellEndpoint := screenB599700Rows02752_02784++screenB599700Rows02784_02816
theorem screenB599700Block02752_02816 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02752 screenB599700Boundary02816 screenB599700Rows02752_02816 :=
  screenB599700Block02752_02784.append screenB599700Block02784_02816

def screenB599700Rows02688_02816 : List CellEndpoint := screenB599700Rows02688_02752++screenB599700Rows02752_02816
theorem screenB599700Block02688_02816 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02688 screenB599700Boundary02816 screenB599700Rows02688_02816 :=
  screenB599700Block02688_02752.append screenB599700Block02752_02816

def screenB599700Rows02560_02816 : List CellEndpoint := screenB599700Rows02560_02688++screenB599700Rows02688_02816
theorem screenB599700Block02560_02816 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02560 screenB599700Boundary02816 screenB599700Rows02560_02816 :=
  screenB599700Block02560_02688.append screenB599700Block02688_02816

def screenB599700Rows02816_02880 : List CellEndpoint := screenB599700Rows02816_02848++screenB599700Rows02848_02880
theorem screenB599700Block02816_02880 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02816 screenB599700Boundary02880 screenB599700Rows02816_02880 :=
  screenB599700Block02816_02848.append screenB599700Block02848_02880

def screenB599700Rows02880_02944 : List CellEndpoint := screenB599700Rows02880_02912++screenB599700Rows02912_02944
theorem screenB599700Block02880_02944 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02880 screenB599700Boundary02944 screenB599700Rows02880_02944 :=
  screenB599700Block02880_02912.append screenB599700Block02912_02944

def screenB599700Rows02816_02944 : List CellEndpoint := screenB599700Rows02816_02880++screenB599700Rows02880_02944
theorem screenB599700Block02816_02944 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02816 screenB599700Boundary02944 screenB599700Rows02816_02944 :=
  screenB599700Block02816_02880.append screenB599700Block02880_02944

def screenB599700Rows02944_03008 : List CellEndpoint := screenB599700Rows02944_02976++screenB599700Rows02976_03008
theorem screenB599700Block02944_03008 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02944 screenB599700Boundary03008 screenB599700Rows02944_03008 :=
  screenB599700Block02944_02976.append screenB599700Block02976_03008

def screenB599700Rows03008_03072 : List CellEndpoint := screenB599700Rows03008_03040++screenB599700Rows03040_03072
theorem screenB599700Block03008_03072 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03008 screenB599700Boundary03072 screenB599700Rows03008_03072 :=
  screenB599700Block03008_03040.append screenB599700Block03040_03072

def screenB599700Rows02944_03072 : List CellEndpoint := screenB599700Rows02944_03008++screenB599700Rows03008_03072
theorem screenB599700Block02944_03072 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02944 screenB599700Boundary03072 screenB599700Rows02944_03072 :=
  screenB599700Block02944_03008.append screenB599700Block03008_03072

def screenB599700Rows02816_03072 : List CellEndpoint := screenB599700Rows02816_02944++screenB599700Rows02944_03072
theorem screenB599700Block02816_03072 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02816 screenB599700Boundary03072 screenB599700Rows02816_03072 :=
  screenB599700Block02816_02944.append screenB599700Block02944_03072

def screenB599700Rows02560_03072 : List CellEndpoint := screenB599700Rows02560_02816++screenB599700Rows02816_03072
theorem screenB599700Block02560_03072 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02560 screenB599700Boundary03072 screenB599700Rows02560_03072 :=
  screenB599700Block02560_02816.append screenB599700Block02816_03072

def screenB599700Rows02048_03072 : List CellEndpoint := screenB599700Rows02048_02560++screenB599700Rows02560_03072
theorem screenB599700Block02048_03072 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02048 screenB599700Boundary03072 screenB599700Rows02048_03072 :=
  screenB599700Block02048_02560.append screenB599700Block02560_03072

end V8.RealModel.ScreenGrid
