import V8Math.ScreenA322300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA322300Rows01536_01568 : List CellEndpoint := [
  ⟨4478906,4708327⟩,
  ⟨4478628,4708061⟩,
  ⟨4478351,4707796⟩,
  ⟨4478073,4707531⟩,
  ⟨4477796,4707266⟩,
  ⟨4477519,4707001⟩,
  ⟨4477242,4706737⟩,
  ⟨4476965,4706472⟩,
  ⟨4476689,4706208⟩,
  ⟨4476412,4705944⟩,
  ⟨4476136,4705680⟩,
  ⟨4475860,4705416⟩,
  ⟨4475584,4705153⟩,
  ⟨4475308,4704889⟩,
  ⟨4475033,4704626⟩,
  ⟨4474757,4704363⟩,
  ⟨4474482,4704100⟩,
  ⟨4474207,4703837⟩,
  ⟨4473932,4703574⟩,
  ⟨4473657,4703311⟩,
  ⟨4473383,4703049⟩,
  ⟨4473108,4702787⟩,
  ⟨4472834,4702525⟩,
  ⟨4472560,4702263⟩,
  ⟨4472286,4702001⟩,
  ⟨4472012,4701739⟩,
  ⟨4471738,4701478⟩,
  ⟨4471465,4701216⟩,
  ⟨4471192,4700955⟩,
  ⟨4470918,4700694⟩,
  ⟨4470645,4700433⟩,
  ⟨4470372,4700173⟩
]

theorem screenA322300Block01536_01568 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01536 screenA322300Boundary01568 screenA322300Rows01536_01568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 1536 screenA322300Rows01536_01568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows01568_01600 : List CellEndpoint := [
  ⟨4470100,4699912⟩,
  ⟨4469827,4699652⟩,
  ⟨4469555,4699392⟩,
  ⟨4469283,4699131⟩,
  ⟨4469010,4698871⟩,
  ⟨4468739,4698612⟩,
  ⟨4468467,4698352⟩,
  ⟨4468195,4698093⟩,
  ⟨4467924,4697833⟩,
  ⟨4467652,4697574⟩,
  ⟨4467381,4697315⟩,
  ⟨4467110,4697056⟩,
  ⟨4466840,4696797⟩,
  ⟨4466569,4696539⟩,
  ⟨4466298,4696280⟩,
  ⟨4466028,4696022⟩,
  ⟨4465758,4695764⟩,
  ⟨4465488,4695506⟩,
  ⟨4465218,4695248⟩,
  ⟨4464948,4694990⟩,
  ⟨4464679,4694733⟩,
  ⟨4464409,4694475⟩,
  ⟨4464140,4694218⟩,
  ⟨4463871,4693961⟩,
  ⟨4463602,4693704⟩,
  ⟨4463333,4693447⟩,
  ⟨4463064,4693191⟩,
  ⟨4462796,4692934⟩,
  ⟨4462528,4692678⟩,
  ⟨4462259,4692422⟩,
  ⟨4461991,4692166⟩,
  ⟨4461723,4691910⟩
]

theorem screenA322300Block01568_01600 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01568 screenA322300Boundary01600 screenA322300Rows01568_01600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 1568 screenA322300Rows01568_01600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows01600_01632 : List CellEndpoint := [
  ⟨4461456,4691654⟩,
  ⟨4461188,4691398⟩,
  ⟨4460921,4691143⟩,
  ⟨4460653,4690888⟩,
  ⟨4460386,4690632⟩,
  ⟨4460119,4690377⟩,
  ⟨4459853,4690122⟩,
  ⟨4459586,4689868⟩,
  ⟨4459319,4689613⟩,
  ⟨4459053,4689359⟩,
  ⟨4458787,4689104⟩,
  ⟨4458521,4688850⟩,
  ⟨4458255,4688596⟩,
  ⟨4457989,4688342⟩,
  ⟨4457723,4688089⟩,
  ⟨4457458,4687835⟩,
  ⟨4457193,4687582⟩,
  ⟨4456927,4687328⟩,
  ⟨4456662,4687075⟩,
  ⟨4456398,4686822⟩,
  ⟨4456133,4686569⟩,
  ⟨4455868,4686317⟩,
  ⟨4455604,4686064⟩,
  ⟨4455340,4685812⟩,
  ⟨4455075,4685559⟩,
  ⟨4454812,4685307⟩,
  ⟨4454548,4685055⟩,
  ⟨4454284,4684803⟩,
  ⟨4454020,4684552⟩,
  ⟨4453757,4684300⟩,
  ⟨4453494,4684049⟩,
  ⟨4453231,4683797⟩
]

theorem screenA322300Block01600_01632 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01600 screenA322300Boundary01632 screenA322300Rows01600_01632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 1600 screenA322300Rows01600_01632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows01632_01664 : List CellEndpoint := [
  ⟨4452968,4683546⟩,
  ⟨4452705,4683295⟩,
  ⟨4452442,4683044⟩,
  ⟨4452180,4682794⟩,
  ⟨4451918,4682543⟩,
  ⟨4451655,4682293⟩,
  ⟨4451393,4682042⟩,
  ⟨4451131,4681792⟩,
  ⟨4450870,4681542⟩,
  ⟨4450608,4681292⟩,
  ⟨4450346,4681043⟩,
  ⟨4450085,4680793⟩,
  ⟨4449824,4680543⟩,
  ⟨4449563,4680294⟩,
  ⟨4449302,4680045⟩,
  ⟨4449041,4679796⟩,
  ⟨4448781,4679547⟩,
  ⟨4448520,4679298⟩,
  ⟨4448260,4679050⟩,
  ⟨4448000,4678801⟩,
  ⟨4447740,4678553⟩,
  ⟨4447480,4678305⟩,
  ⟨4447220,4678057⟩,
  ⟨4446960,4677809⟩,
  ⟨4446701,4677561⟩,
  ⟨4446442,4677313⟩,
  ⟨4446182,4677066⟩,
  ⟨4445923,4676818⟩,
  ⟨4445664,4676571⟩,
  ⟨4445406,4676324⟩,
  ⟨4445147,4676077⟩,
  ⟨4444889,4675830⟩
]

theorem screenA322300Block01632_01664 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01632 screenA322300Boundary01664 screenA322300Rows01632_01664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 1632 screenA322300Rows01632_01664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows01664_01696 : List CellEndpoint := [
  ⟨4444630,4675583⟩,
  ⟨4444372,4675337⟩,
  ⟨4444114,4675090⟩,
  ⟨4443856,4674844⟩,
  ⟨4443598,4674598⟩,
  ⟨4443341,4674352⟩,
  ⟨4443083,4674106⟩,
  ⟨4442826,4673860⟩,
  ⟨4442569,4673615⟩,
  ⟨4442312,4673369⟩,
  ⟨4442055,4673124⟩,
  ⟨4441798,4672879⟩,
  ⟨4441541,4672633⟩,
  ⟨4441285,4672389⟩,
  ⟨4441028,4672144⟩,
  ⟨4440772,4671899⟩,
  ⟨4440516,4671654⟩,
  ⟨4440260,4671410⟩,
  ⟨4440004,4671166⟩,
  ⟨4439749,4670922⟩,
  ⟨4439493,4670678⟩,
  ⟨4439238,4670434⟩,
  ⟨4438982,4670190⟩,
  ⟨4438727,4669946⟩,
  ⟨4438472,4669703⟩,
  ⟨4438217,4669460⟩,
  ⟨4437963,4669216⟩,
  ⟨4437708,4668973⟩,
  ⟨4437454,4668730⟩,
  ⟨4437199,4668488⟩,
  ⟨4436945,4668245⟩,
  ⟨4436691,4668002⟩
]

theorem screenA322300Block01664_01696 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01664 screenA322300Boundary01696 screenA322300Rows01664_01696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 1664 screenA322300Rows01664_01696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows01696_01728 : List CellEndpoint := [
  ⟨4436437,4667760⟩,
  ⟨4436184,4667518⟩,
  ⟨4435930,4667275⟩,
  ⟨4435677,4667033⟩,
  ⟨4435423,4666792⟩,
  ⟨4435170,4666550⟩,
  ⟨4434917,4666308⟩,
  ⟨4434664,4666067⟩,
  ⟨4434411,4665825⟩,
  ⟨4434159,4665584⟩,
  ⟨4433906,4665343⟩,
  ⟨4433654,4665102⟩,
  ⟨4433401,4664861⟩,
  ⟨4433149,4664620⟩,
  ⟨4432897,4664380⟩,
  ⟨4432645,4664139⟩,
  ⟨4432394,4663899⟩,
  ⟨4432142,4663659⟩,
  ⟨4431891,4663419⟩,
  ⟨4431639,4663179⟩,
  ⟨4431388,4662939⟩,
  ⟨4431137,4662699⟩,
  ⟨4430886,4662460⟩,
  ⟨4430635,4662220⟩,
  ⟨4430385,4661981⟩,
  ⟨4430134,4661742⟩,
  ⟨4429884,4661503⟩,
  ⟨4429633,4661264⟩,
  ⟨4429383,4661025⟩,
  ⟨4429133,4660786⟩,
  ⟨4428883,4660548⟩,
  ⟨4428634,4660309⟩
]

theorem screenA322300Block01696_01728 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01696 screenA322300Boundary01728 screenA322300Rows01696_01728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 1696 screenA322300Rows01696_01728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows01728_01760 : List CellEndpoint := [
  ⟨4428384,4660071⟩,
  ⟨4428135,4659833⟩,
  ⟨4427885,4659595⟩,
  ⟨4427636,4659357⟩,
  ⟨4427387,4659119⟩,
  ⟨4427138,4658881⟩,
  ⟨4426889,4658644⟩,
  ⟨4426641,4658406⟩,
  ⟨4426392,4658169⟩,
  ⟨4426144,4657932⟩,
  ⟨4425895,4657695⟩,
  ⟨4425647,4657458⟩,
  ⟨4425399,4657221⟩,
  ⟨4425151,4656985⟩,
  ⟨4424903,4656748⟩,
  ⟨4424656,4656512⟩,
  ⟨4424408,4656275⟩,
  ⟨4424161,4656039⟩,
  ⟨4423914,4655803⟩,
  ⟨4423666,4655567⟩,
  ⟨4423419,4655331⟩,
  ⟨4423173,4655096⟩,
  ⟨4422926,4654860⟩,
  ⟨4422679,4654625⟩,
  ⟨4422433,4654390⟩,
  ⟨4422186,4654154⟩,
  ⟨4421940,4653919⟩,
  ⟨4421694,4653684⟩,
  ⟨4421448,4653450⟩,
  ⟨4421202,4653215⟩,
  ⟨4420956,4652980⟩,
  ⟨4420711,4652746⟩
]

theorem screenA322300Block01728_01760 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01728 screenA322300Boundary01760 screenA322300Rows01728_01760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 1728 screenA322300Rows01728_01760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows01760_01792 : List CellEndpoint := [
  ⟨4420465,4652512⟩,
  ⟨4420220,4652277⟩,
  ⟨4419975,4652043⟩,
  ⟨4419730,4651809⟩,
  ⟨4419485,4651576⟩,
  ⟨4419240,4651342⟩,
  ⟨4418995,4651108⟩,
  ⟨4418751,4650875⟩,
  ⟨4418506,4650641⟩,
  ⟨4418262,4650408⟩,
  ⟨4418018,4650175⟩,
  ⟨4417774,4649942⟩,
  ⟨4417530,4649709⟩,
  ⟨4417286,4649477⟩,
  ⟨4417042,4649244⟩,
  ⟨4416798,4649011⟩,
  ⟨4416555,4648779⟩,
  ⟨4416312,4648547⟩,
  ⟨4416068,4648315⟩,
  ⟨4415825,4648083⟩,
  ⟨4415582,4647851⟩,
  ⟨4415340,4647619⟩,
  ⟨4415097,4647387⟩,
  ⟨4414854,4647156⟩,
  ⟨4414612,4646924⟩,
  ⟨4414370,4646693⟩,
  ⟨4414127,4646462⟩,
  ⟨4413885,4646231⟩,
  ⟨4413643,4646000⟩,
  ⟨4413401,4645769⟩,
  ⟨4413160,4645538⟩,
  ⟨4412918,4645308⟩
]

theorem screenA322300Block01760_01792 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01760 screenA322300Boundary01792 screenA322300Rows01760_01792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 1760 screenA322300Rows01760_01792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows01792_01824 : List CellEndpoint := [
  ⟨4412677,4645077⟩,
  ⟨4412435,4644847⟩,
  ⟨4412194,4644617⟩,
  ⟨4411953,4644387⟩,
  ⟨4411712,4644157⟩,
  ⟨4411471,4643927⟩,
  ⟨4411230,4643697⟩,
  ⟨4410990,4643467⟩,
  ⟨4410749,4643238⟩,
  ⟨4410509,4643009⟩,
  ⟨4410269,4642779⟩,
  ⟨4410028,4642550⟩,
  ⟨4409788,4642321⟩,
  ⟨4409548,4642092⟩,
  ⟨4409309,4641863⟩,
  ⟨4409069,4641635⟩,
  ⟨4408830,4641406⟩,
  ⟨4408590,4641177⟩,
  ⟨4408351,4640949⟩,
  ⟨4408112,4640721⟩,
  ⟨4407873,4640493⟩,
  ⟨4407634,4640265⟩,
  ⟨4407395,4640037⟩,
  ⟨4407156,4639809⟩,
  ⟨4406918,4639581⟩,
  ⟨4406679,4639354⟩,
  ⟨4406441,4639126⟩,
  ⟨4406203,4638899⟩,
  ⟨4405964,4638672⟩,
  ⟨4405727,4638445⟩,
  ⟨4405489,4638218⟩,
  ⟨4405251,4637991⟩
]

theorem screenA322300Block01792_01824 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01792 screenA322300Boundary01824 screenA322300Rows01792_01824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 1792 screenA322300Rows01792_01824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows01824_01856 : List CellEndpoint := [
  ⟨4405013,4637764⟩,
  ⟨4404776,4637537⟩,
  ⟨4404538,4637311⟩,
  ⟨4404301,4637085⟩,
  ⟨4404064,4636858⟩,
  ⟨4403827,4636632⟩,
  ⟨4403590,4636406⟩,
  ⟨4403353,4636180⟩,
  ⟨4403117,4635954⟩,
  ⟨4402880,4635728⟩,
  ⟨4402644,4635503⟩,
  ⟨4402407,4635277⟩,
  ⟨4402171,4635052⟩,
  ⟨4401935,4634827⟩,
  ⟨4401699,4634602⟩,
  ⟨4401463,4634376⟩,
  ⟨4401227,4634152⟩,
  ⟨4400992,4633927⟩,
  ⟨4400756,4633702⟩,
  ⟨4400521,4633477⟩,
  ⟨4400286,4633253⟩,
  ⟨4400050,4633028⟩,
  ⟨4399815,4632804⟩,
  ⟨4399580,4632580⟩,
  ⟨4399346,4632356⟩,
  ⟨4399111,4632132⟩,
  ⟨4398876,4631908⟩,
  ⟨4398642,4631685⟩,
  ⟨4398408,4631461⟩,
  ⟨4398173,4631237⟩,
  ⟨4397939,4631014⟩,
  ⟨4397705,4630791⟩
]

theorem screenA322300Block01824_01856 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01824 screenA322300Boundary01856 screenA322300Rows01824_01856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 1824 screenA322300Rows01824_01856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows01856_01888 : List CellEndpoint := [
  ⟨4397471,4630568⟩,
  ⟨4397238,4630345⟩,
  ⟨4397004,4630122⟩,
  ⟨4396770,4629899⟩,
  ⟨4396537,4629676⟩,
  ⟨4396304,4629453⟩,
  ⟨4396070,4629231⟩,
  ⟨4395837,4629009⟩,
  ⟨4395604,4628786⟩,
  ⟨4395371,4628564⟩,
  ⟨4395139,4628342⟩,
  ⟨4394906,4628120⟩,
  ⟨4394673,4627898⟩,
  ⟨4394441,4627677⟩,
  ⟨4394209,4627455⟩,
  ⟨4393977,4627233⟩,
  ⟨4393745,4627012⟩,
  ⟨4393513,4626791⟩,
  ⟨4393281,4626569⟩,
  ⟨4393049,4626348⟩,
  ⟨4392817,4626127⟩,
  ⟨4392586,4625907⟩,
  ⟨4392354,4625686⟩,
  ⟨4392123,4625465⟩,
  ⟨4391892,4625245⟩,
  ⟨4391661,4625024⟩,
  ⟨4391430,4624804⟩,
  ⟨4391199,4624584⟩,
  ⟨4390968,4624363⟩,
  ⟨4390738,4624143⟩,
  ⟨4390507,4623924⟩,
  ⟨4390277,4623704⟩
]

theorem screenA322300Block01856_01888 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01856 screenA322300Boundary01888 screenA322300Rows01856_01888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 1856 screenA322300Rows01856_01888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows01888_01920 : List CellEndpoint := [
  ⟨4390047,4623484⟩,
  ⟨4389816,4623265⟩,
  ⟨4389586,4623045⟩,
  ⟨4389356,4622826⟩,
  ⟨4389127,4622606⟩,
  ⟨4388897,4622387⟩,
  ⟨4388667,4622168⟩,
  ⟨4388438,4621949⟩,
  ⟨4388208,4621730⟩,
  ⟨4387979,4621512⟩,
  ⟨4387750,4621293⟩,
  ⟨4387521,4621075⟩,
  ⟨4387292,4620856⟩,
  ⟨4387063,4620638⟩,
  ⟨4386834,4620420⟩,
  ⟨4386606,4620202⟩,
  ⟨4386377,4619984⟩,
  ⟨4386149,4619766⟩,
  ⟨4385920,4619548⟩,
  ⟨4385692,4619330⟩,
  ⟨4385464,4619113⟩,
  ⟨4385236,4618895⟩,
  ⟨4385008,4618678⟩,
  ⟨4384780,4618461⟩,
  ⟨4384553,4618243⟩,
  ⟨4384325,4618026⟩,
  ⟨4384098,4617809⟩,
  ⟨4383870,4617593⟩,
  ⟨4383643,4617376⟩,
  ⟨4383416,4617159⟩,
  ⟨4383189,4616943⟩,
  ⟨4382962,4616726⟩
]

theorem screenA322300Block01888_01920 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01888 screenA322300Boundary01920 screenA322300Rows01888_01920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 1888 screenA322300Rows01888_01920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows01920_01952 : List CellEndpoint := [
  ⟨4382735,4616510⟩,
  ⟨4382509,4616294⟩,
  ⟨4382282,4616077⟩,
  ⟨4382056,4615861⟩,
  ⟨4381829,4615646⟩,
  ⟨4381603,4615430⟩,
  ⟨4381377,4615214⟩,
  ⟨4381151,4614998⟩,
  ⟨4380925,4614783⟩,
  ⟨4380699,4614568⟩,
  ⟨4380473,4614352⟩,
  ⟨4380248,4614137⟩,
  ⟨4380022,4613922⟩,
  ⟨4379797,4613707⟩,
  ⟨4379571,4613492⟩,
  ⟨4379346,4613277⟩,
  ⟨4379121,4613063⟩,
  ⟨4378896,4612848⟩,
  ⟨4378671,4612634⟩,
  ⟨4378447,4612419⟩,
  ⟨4378222,4612205⟩,
  ⟨4377997,4611991⟩,
  ⟨4377773,4611777⟩,
  ⟨4377549,4611563⟩,
  ⟨4377324,4611349⟩,
  ⟨4377100,4611135⟩,
  ⟨4376876,4610921⟩,
  ⟨4376652,4610708⟩,
  ⟨4376428,4610494⟩,
  ⟨4376205,4610281⟩,
  ⟨4375981,4610068⟩,
  ⟨4375757,4609854⟩
]

theorem screenA322300Block01920_01952 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01920 screenA322300Boundary01952 screenA322300Rows01920_01952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 1920 screenA322300Rows01920_01952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows01952_01984 : List CellEndpoint := [
  ⟨4375534,4609641⟩,
  ⟨4375311,4609428⟩,
  ⟨4375088,4609216⟩,
  ⟨4374864,4609003⟩,
  ⟨4374641,4608790⟩,
  ⟨4374419,4608577⟩,
  ⟨4374196,4608365⟩,
  ⟨4373973,4608153⟩,
  ⟨4373750,4607940⟩,
  ⟨4373528,4607728⟩,
  ⟨4373306,4607516⟩,
  ⟨4373083,4607304⟩,
  ⟨4372861,4607092⟩,
  ⟨4372639,4606880⟩,
  ⟨4372417,4606669⟩,
  ⟨4372195,4606457⟩,
  ⟨4371973,4606246⟩,
  ⟨4371752,4606034⟩,
  ⟨4371530,4605823⟩,
  ⟨4371309,4605612⟩,
  ⟨4371087,4605401⟩,
  ⟨4370866,4605190⟩,
  ⟨4370645,4604979⟩,
  ⟨4370424,4604768⟩,
  ⟨4370203,4604557⟩,
  ⟨4369982,4604347⟩,
  ⟨4369761,4604136⟩,
  ⟨4369541,4603926⟩,
  ⟨4369320,4603716⟩,
  ⟨4369100,4603505⟩,
  ⟨4368880,4603295⟩,
  ⟨4368659,4603085⟩
]

theorem screenA322300Block01952_01984 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01952 screenA322300Boundary01984 screenA322300Rows01952_01984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 1952 screenA322300Rows01952_01984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows01984_02016 : List CellEndpoint := [
  ⟨4368439,4602875⟩,
  ⟨4368219,4602666⟩,
  ⟨4367999,4602456⟩,
  ⟨4367779,4602246⟩,
  ⟨4367560,4602037⟩,
  ⟨4367340,4601827⟩,
  ⟨4367120,4601618⟩,
  ⟨4366901,4601409⟩,
  ⟨4366682,4601199⟩,
  ⟨4366462,4600990⟩,
  ⟨4366243,4600781⟩,
  ⟨4366024,4600573⟩,
  ⟨4365805,4600364⟩,
  ⟨4365586,4600155⟩,
  ⟨4365368,4599947⟩,
  ⟨4365149,4599738⟩,
  ⟨4364931,4599530⟩,
  ⟨4364712,4599321⟩,
  ⟨4364494,4599113⟩,
  ⟨4364276,4598905⟩,
  ⟨4364057,4598697⟩,
  ⟨4363839,4598489⟩,
  ⟨4363621,4598281⟩,
  ⟨4363404,4598074⟩,
  ⟨4363186,4597866⟩,
  ⟨4362968,4597659⟩,
  ⟨4362751,4597451⟩,
  ⟨4362533,4597244⟩,
  ⟨4362316,4597037⟩,
  ⟨4362099,4596829⟩,
  ⟨4361881,4596622⟩,
  ⟨4361664,4596415⟩
]

theorem screenA322300Block01984_02016 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01984 screenA322300Boundary02016 screenA322300Rows01984_02016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 1984 screenA322300Rows01984_02016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows02016_02048 : List CellEndpoint := [
  ⟨4361447,4596209⟩,
  ⟨4361231,4596002⟩,
  ⟨4361014,4595795⟩,
  ⟨4360797,4595589⟩,
  ⟨4360581,4595382⟩,
  ⟨4360364,4595176⟩,
  ⟨4360148,4594969⟩,
  ⟨4359931,4594763⟩,
  ⟨4359715,4594557⟩,
  ⟨4359499,4594351⟩,
  ⟨4359283,4594145⟩,
  ⟨4359067,4593939⟩,
  ⟨4358851,4593734⟩,
  ⟨4358636,4593528⟩,
  ⟨4358420,4593322⟩,
  ⟨4358205,4593117⟩,
  ⟨4357989,4592912⟩,
  ⟨4357774,4592706⟩,
  ⟨4357559,4592501⟩,
  ⟨4357344,4592296⟩,
  ⟨4357129,4592091⟩,
  ⟨4356914,4591886⟩,
  ⟨4356699,4591681⟩,
  ⟨4356484,4591477⟩,
  ⟨4356269,4591272⟩,
  ⟨4356055,4591067⟩,
  ⟨4355840,4590863⟩,
  ⟨4355626,4590659⟩,
  ⟨4355412,4590454⟩,
  ⟨4355198,4590250⟩,
  ⟨4354984,4590046⟩,
  ⟨4354770,4589842⟩
]

theorem screenA322300Block02016_02048 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02016 screenA322300Boundary02048 screenA322300Rows02016_02048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 2016 screenA322300Rows02016_02048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows01536_01600 : List CellEndpoint := screenA322300Rows01536_01568++screenA322300Rows01568_01600
theorem screenA322300Block01536_01600 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01536 screenA322300Boundary01600 screenA322300Rows01536_01600 :=
  screenA322300Block01536_01568.append screenA322300Block01568_01600

def screenA322300Rows01600_01664 : List CellEndpoint := screenA322300Rows01600_01632++screenA322300Rows01632_01664
theorem screenA322300Block01600_01664 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01600 screenA322300Boundary01664 screenA322300Rows01600_01664 :=
  screenA322300Block01600_01632.append screenA322300Block01632_01664

def screenA322300Rows01536_01664 : List CellEndpoint := screenA322300Rows01536_01600++screenA322300Rows01600_01664
theorem screenA322300Block01536_01664 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01536 screenA322300Boundary01664 screenA322300Rows01536_01664 :=
  screenA322300Block01536_01600.append screenA322300Block01600_01664

def screenA322300Rows01664_01728 : List CellEndpoint := screenA322300Rows01664_01696++screenA322300Rows01696_01728
theorem screenA322300Block01664_01728 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01664 screenA322300Boundary01728 screenA322300Rows01664_01728 :=
  screenA322300Block01664_01696.append screenA322300Block01696_01728

def screenA322300Rows01728_01792 : List CellEndpoint := screenA322300Rows01728_01760++screenA322300Rows01760_01792
theorem screenA322300Block01728_01792 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01728 screenA322300Boundary01792 screenA322300Rows01728_01792 :=
  screenA322300Block01728_01760.append screenA322300Block01760_01792

def screenA322300Rows01664_01792 : List CellEndpoint := screenA322300Rows01664_01728++screenA322300Rows01728_01792
theorem screenA322300Block01664_01792 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01664 screenA322300Boundary01792 screenA322300Rows01664_01792 :=
  screenA322300Block01664_01728.append screenA322300Block01728_01792

def screenA322300Rows01536_01792 : List CellEndpoint := screenA322300Rows01536_01664++screenA322300Rows01664_01792
theorem screenA322300Block01536_01792 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01536 screenA322300Boundary01792 screenA322300Rows01536_01792 :=
  screenA322300Block01536_01664.append screenA322300Block01664_01792

def screenA322300Rows01792_01856 : List CellEndpoint := screenA322300Rows01792_01824++screenA322300Rows01824_01856
theorem screenA322300Block01792_01856 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01792 screenA322300Boundary01856 screenA322300Rows01792_01856 :=
  screenA322300Block01792_01824.append screenA322300Block01824_01856

def screenA322300Rows01856_01920 : List CellEndpoint := screenA322300Rows01856_01888++screenA322300Rows01888_01920
theorem screenA322300Block01856_01920 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01856 screenA322300Boundary01920 screenA322300Rows01856_01920 :=
  screenA322300Block01856_01888.append screenA322300Block01888_01920

def screenA322300Rows01792_01920 : List CellEndpoint := screenA322300Rows01792_01856++screenA322300Rows01856_01920
theorem screenA322300Block01792_01920 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01792 screenA322300Boundary01920 screenA322300Rows01792_01920 :=
  screenA322300Block01792_01856.append screenA322300Block01856_01920

def screenA322300Rows01920_01984 : List CellEndpoint := screenA322300Rows01920_01952++screenA322300Rows01952_01984
theorem screenA322300Block01920_01984 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01920 screenA322300Boundary01984 screenA322300Rows01920_01984 :=
  screenA322300Block01920_01952.append screenA322300Block01952_01984

def screenA322300Rows01984_02048 : List CellEndpoint := screenA322300Rows01984_02016++screenA322300Rows02016_02048
theorem screenA322300Block01984_02048 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01984 screenA322300Boundary02048 screenA322300Rows01984_02048 :=
  screenA322300Block01984_02016.append screenA322300Block02016_02048

def screenA322300Rows01920_02048 : List CellEndpoint := screenA322300Rows01920_01984++screenA322300Rows01984_02048
theorem screenA322300Block01920_02048 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01920 screenA322300Boundary02048 screenA322300Rows01920_02048 :=
  screenA322300Block01920_01984.append screenA322300Block01984_02048

def screenA322300Rows01792_02048 : List CellEndpoint := screenA322300Rows01792_01920++screenA322300Rows01920_02048
theorem screenA322300Block01792_02048 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01792 screenA322300Boundary02048 screenA322300Rows01792_02048 :=
  screenA322300Block01792_01920.append screenA322300Block01920_02048

def screenA322300Rows01536_02048 : List CellEndpoint := screenA322300Rows01536_01792++screenA322300Rows01792_02048
theorem screenA322300Block01536_02048 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01536 screenA322300Boundary02048 screenA322300Rows01536_02048 :=
  screenA322300Block01536_01792.append screenA322300Block01792_02048

end V8.RealModel.ScreenGrid
